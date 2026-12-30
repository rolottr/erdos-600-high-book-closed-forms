/-
Definitions of trianglesContaining, Erdos600Prop and eFunction adapted from
Formal Conjectures, commit d3b74b2516d5aff14ed558968a7459b6718af234.
Copyright 2025, 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
import Half
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Sym
import Mathlib.Order.ConditionallyCompleteLattice.Basic
open Finset SimpleGraph

open scoped Classical in
noncomputable def SimpleGraph.trianglesContaining {α : Type*} [Fintype α] (G : SimpleGraph α)
    (uv : Sym2 α) : Finset (Finset α) :=
  (G.cliqueFinset 3).filter (fun t ↦ uv.toFinset ⊆ t)

namespace Erdos600

open scoped Classical in
def Erdos600Prop (n : ℕ) (e : ℕ) (r : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), G.edgeFinset.card ≥ e →
  (∀ uv ∈ G.edgeFinset, (G.trianglesContaining uv).Nonempty) →
  ∃ uv ∈ G.edgeFinset, r ≤ (G.trianglesContaining uv).card

noncomputable def eFunction (n : ℕ) (r : ℕ) : ℕ := sInf {e : ℕ | Erdos600Prop n e r}

open scoped Classical

variable {n : ℕ}

private def pairs (t : Finset (Fin n)) := t.sym2 \ t.image Sym2.diag

private theorem pair_mem {e : Sym2 (Fin n)} {t : Finset (Fin n)} :
    e ∈ pairs t ↔ ¬ e.IsDiag ∧ e.toFinset ⊆ t := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [pairs, mem_sdiff, mk_mem_sym2_iff, Sym2.mk_isDiag_iff, Sym2.toFinset_mk_eq]
    constructor
    · rintro ⟨⟨hx,hy⟩,hne⟩
      refine ⟨fun h => hne (mem_image.mpr ⟨x,hx,by rw [← h]; rfl⟩), ?_⟩
      exact insert_subset hx (singleton_subset_iff.mpr hy)
    · rintro ⟨hne,h⟩
      refine ⟨⟨h (by simp), h (by simp)⟩, ?_⟩
      rintro hm
      obtain ⟨z,_,he⟩ := mem_image.mp hm
      exact hne (Sym2.mk_isDiag_iff.mp (he ▸ (show (Sym2.diag z).IsDiag by simp)))

private theorem pair_card (t : Finset (Fin n)) :
    (pairs t).card = (t.card + 1).choose 2 - t.card := by
  have hs : t.image Sym2.diag ⊆ t.sym2 := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact diag_mem_sym2_iff.mpr hx
  rw [pairs, card_sdiff_of_subset hs, card_sym2, card_image_of_injective _ Sym2.diag_injective]

private theorem pair_linear {s t : Finset (Fin n)} (hs : s.card = 3)
    (ht : t.card = 3) (hne : s ≠ t) : (pairs s ∩ pairs t).card ≤ 1 := by
  have he : pairs s ∩ pairs t = pairs (s ∩ t) := by
    ext e
    simp [pair_mem, subset_inter_iff, and_assoc, and_left_comm]
  have hl : (s ∩ t).card < 3 := by
    by_contra! h
    exact hne ((eq_of_subset_of_card_le inter_subset_left (hs ▸ h : s.card ≤ (s ∩ t).card)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (ht ▸ h : t.card ≤ (s ∩ t).card)))
  rw [he, pair_card]
  have hc : (s ∩ t).card = 0 ∨ (s ∩ t).card = 1 ∨ (s ∩ t).card = 2 := by omega
  rcases hc with h | h | h <;> rw [h] <;> decide

private theorem clique_pairs {G : SimpleGraph (Fin n)} {t : Finset (Fin n)} :
    G.IsNClique 3 t ↔ t.card = 3 ∧ pairs t ⊆ G.edgeFinset := by
  rw [isNClique_iff]
  constructor
  · rintro ⟨hc, ht⟩
    refine ⟨ht, ?_⟩
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      obtain ⟨hne, hs⟩ := pair_mem.mp he
      rw [Sym2.toFinset_mk_eq] at hs
      exact mem_edgeFinset.mpr (hc (hs (by simp : x ∈ ({x,y} : Finset (Fin n))))
        (hs (by simp : y ∈ ({x,y} : Finset (Fin n)))) (mt Sym2.mk_isDiag_iff.mpr hne))
  · rintro ⟨ht, hs⟩
    refine ⟨?_, ht⟩
    intro x hx y hy hne
    change s(x,y) ∈ G.edgeSet
    apply mem_edgeFinset.mp
    apply hs
    rw [pair_mem, Sym2.toFinset_mk_eq]
    exact ⟨mt Sym2.mk_isDiag_iff.mp hne, insert_subset hx (singleton_subset_iff.mpr hy)⟩

private theorem mem_triangle {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)}
    (he : e ∈ G.edgeFinset) {t : Finset (Fin n)} :
    t ∈ G.trianglesContaining e ↔ G.IsNClique 3 t ∧ e ∈ pairs t := by
  simp [trianglesContaining, pair_mem, G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he)]
  intro _
  have eq : @Sym2.toFinset (Fin n) (Classical.typeDecidableEq _) e = e.toFinset := by
    rw [Subsingleton.elim (Classical.typeDecidableEq (Fin n)) (inferInstance : DecidableEq (Fin n))]
  exact iff_of_eq (congrArg (fun s => s ⊆ t) eq)


theorem extract_half (G : SimpleGraph (Fin n))
    (books : ∀ e ∈ G.edgeFinset, (G.trianglesContaining e).card = 1 ∨
      (G.trianglesContaining e).card = 2) :
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ G.edgeFinset.card ≤ 2 * H.edgeFinset.card ∧
      ∀ e ∈ H.edgeFinset, (H.trianglesContaining e).card = 1 := by
  let V := ↥(G.cliqueFinset 3)
  let T (v : V) := pairs v.val
  have hc (v : V) := clique_pairs.mp (mem_cliqueFinset_iff.mp v.property)
  have th (v : V) : (T v).card = 3 := by
    unfold T
    rw [pair_card, (hc v).1]
    decide
  have lin (v w : V) (hne : v ≠ w) : (T v ∩ T w).card ≤ 1 :=
    pair_linear (hc v).1 (hc w).1 (fun h => hne (Subtype.ext h))
  have count (e) (he : e ∈ G.edgeFinset) :
      (univ.filter fun v => e ∈ T v).card = (G.trianglesContaining e).card := by
    apply card_bij (fun v _ => v.val)
    · intro v hv
      exact (mem_triangle he).mpr ⟨mem_cliqueFinset_iff.mp v.property, (mem_filter.mp hv).2⟩
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · intro t ht
      obtain ⟨ha,hb⟩ := (mem_triangle he).mp ht
      exact ⟨⟨t,mem_cliqueFinset_iff.mpr ha⟩, mem_filter.mpr ⟨mem_univ _,hb⟩, rfl⟩
  obtain ⟨U, usub, hu, prop⟩ := TrianglePacking.half_extraction G.edgeFinset T
    (fun v => (hc v).2) th lin (fun e he => by rw [count e he]; exact books e he)
  obtain ⟨H, edge⟩ : ∃ H : SimpleGraph (Fin n), H.edgeFinset = U := by
    refine ⟨fromEdgeSet (↑U), ?_⟩
    ext e
    have hmem (J : SimpleGraph (Fin n)) : e ∈ J.edgeFinset ↔ e ∈ J.edgeSet := mem_edgeFinset
    rw [hmem]
    rw [edgeSet_fromEdgeSet]
    exact ⟨fun h => h.1, fun h => ⟨h, G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (usub h))⟩⟩
  have le : H ≤ G := by
    apply edgeSet_subset_edgeSet.mp
    intro e he
    exact mem_edgeFinset.mp (usub (edge ▸ (mem_edgeFinset.mpr he : e ∈ H.edgeFinset)))
  refine ⟨H, le, by rw [edge]; exact hu, ?_⟩
  intro e he
  obtain ⟨v, ⟨hev,hv⟩, unique⟩ := prop e (edge ▸ he)
  rw [card_eq_one]
  refine ⟨v.val, ?_⟩
  ext t
  rw [mem_triangle he, mem_singleton]
  constructor
  · rintro ⟨hct, het⟩
    let w : V := ⟨t, mem_cliqueFinset_iff.mpr (hct.mono le)⟩
    have eq := unique w ⟨het, by rw [← edge]; exact (clique_pairs.mp hct).2⟩
    exact congrArg Subtype.val eq
  · rintro rfl
    exact ⟨clique_pairs.mpr ⟨(hc v).1, by rw [edge]; exact hv⟩, hev⟩


private theorem threshold (n r : ℕ) : Erdos600Prop n (eFunction n r) r := by
  apply Nat.sInf_mem (s := {e : ℕ | Erdos600Prop n e r})
  refine ⟨Fintype.card (Sym2 (Fin n)) + 1, ?_⟩
  intro G ge
  have hh := card_le_univ G.edgeFinset
  omega

theorem consecutive_two (n : ℕ) : eFunction n 3 + 1 ≤ 2 * eFunction n 2 := by
  have pos : 0 < eFunction n 2 := by
    by_contra! h
    obtain ⟨e, he, _⟩ := threshold n 2 ⊥ (h.trans (Nat.zero_le _)) (by simp)
    simp at he
  have bound : Erdos600Prop n (2 * eFunction n 2 - 1) 3 := by
    intro G ge cov
    by_contra! bad
    have books : ∀ e ∈ G.edgeFinset, (G.trianglesContaining e).card = 1 ∨
        (G.trianglesContaining e).card = 2 := by
      intro e he
      have lo := card_pos.mpr (cov e he)
      have hi := bad e he
      omega
    obtain ⟨H, _, hh, one⟩ := extract_half G books
    have high : H.edgeFinset.card ≥ eFunction n 2 := by omega
    obtain ⟨e, he, htwo⟩ := threshold n 2 H high (fun e he =>
      card_pos.mp (by rw [one e he]; decide))
    rw [one e he] at htwo
    omega
  have h : eFunction n 3 ≤ 2 * eFunction n 2 - 1 :=
    Nat.sInf_le (s := {e : ℕ | Erdos600Prop n e 3}) bound
  omega

end Erdos600
