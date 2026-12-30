/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Analysis.PSeries
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Extremal.ErdosStoneSimonovits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Fixed-order extensions for the consecutive triangle thresholds -/

namespace Erdos600.Structural

open scoped Classical in
/--
Let $e(n,r)$ be minimal such that every graph on $n$ vertices with at least $e(n,r)$ edges,
each edge contained in at least one triangle, must have an edge contained in at least
$r$ triangles.
-/
def Erdos600Prop (n : ℕ) (e : ℕ) (r : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), G.edgeFinset.card ≥ e →
  (∀ uv ∈ G.edgeFinset, (G.trianglesContaining uv).Nonempty) →
  ∃ uv ∈ G.edgeFinset, r ≤ (G.trianglesContaining uv).card

noncomputable def eFunction (n : ℕ) (r : ℕ) : ℕ := sInf {e : ℕ | Erdos600Prop n e r}
end Erdos600.Structural

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

variable {n r : ℕ} {G H : SimpleGraph (Fin n)} {x y : Fin n}

section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}

/-- Common vertices count pages only when the spine is an edge. -/
noncomputable def pages (G : SimpleGraph V) (x y : V) : Finset V :=
  univ.filter fun z => G.Adj x z ∧ G.Adj y z

@[simp] theorem mem_pages {z : V} :
    z ∈ pages G x y ↔ G.Adj x z ∧ G.Adj y z := by simp [pages]

theorem pages_card (h : G.Adj x y) :
    (pages G x y).card = (G.trianglesContaining s(x,y)).card := by
  apply card_bij (fun z _ => ({x,y,z} : Finset V))
  · intro z hz
    obtain ⟨hx, hy⟩ := mem_pages.mp hz
    exact mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨h,hx,hy⟩),
      by simp [Sym2.toFinset_mk_eq, subset_iff]⟩
  · intro z hz w _ he
    have hz' : z ∈ ({x,y,w} : Finset V) := he ▸ by simp
    obtain ⟨hx, hy⟩ := mem_pages.mp hz
    simpa [hx.ne.symm, hy.ne.symm] using hz'
  · intro t ht
    obtain ⟨ht, hs⟩ := mem_filter.mp ht
    obtain ⟨hc, hn⟩ := (G.isNClique_iff).mp (mem_cliqueFinset_iff.mp ht)
    rw [Sym2.toFinset_mk_eq] at hs
    obtain ⟨z, hz, hne⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x,y} : Finset V).card < t.card by simp [hn,h.ne])
    simp only [mem_insert, mem_singleton, not_or] at hne
    have hx := hs (show x ∈ ({x,y} : Finset V) by simp)
    have hy := hs (show y ∈ ({x,y} : Finset V) by simp)
    refine ⟨z, mem_pages.mpr ⟨hc hx hz (Ne.symm hne.1), hc hy hz (Ne.symm hne.2)⟩, ?_⟩
    exact eq_of_subset_of_card_le (by simp [subset_iff, hx,hy,hz])
      (by simp [hn, h.ne, (Ne.symm hne.1), (Ne.symm hne.2)])

end

def Admissible (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → (pages G x y).Nonempty ∧ (pages G x y).card < r

theorem admissible_iff :
    Admissible G r ↔ ∀ e ∈ G.edgeFinset,
      (G.trianglesContaining e).Nonempty ∧ (G.trianglesContaining e).card < r := by
  constructor
  · intro h e
    induction e using Sym2.ind with
    | h x y =>
      intro he
      have ha : G.Adj x y := mem_edgeFinset.mp he
      simpa only [← card_pos, pages_card ha] using h ha
  · intro h x y ha
    simpa only [← card_pos, pages_card ha] using
      h s(x,y) (mem_edgeFinset.mpr ha)

theorem threshold (n r : ℕ) : Erdos600Prop n (eFunction n r) r := by
  apply Nat.sInf_mem (s := {e | Erdos600Prop n e r})
  refine ⟨Fintype.card (Sym2 (Fin n)) + 1, ?_⟩
  intro G h
  exact False.elim ((Nat.not_succ_le_self _) (h.trans (card_le_univ _)))

theorem Admissible.lt_threshold (ha : Admissible G r) :
    G.edgeFinset.card < eFunction n r := by
  have a := admissible_iff.mp ha
  by_contra! h
  obtain ⟨e, he, hl⟩ := threshold n r G h (fun e he => (a e he).1)
  exact (a e he).2.not_ge hl

theorem threshold_pos (n r : ℕ) : 0 < eFunction n r := by
  have h : Admissible (⊥ : SimpleGraph (Fin n)) r := by
    intro x y he
    exact False.elim he
  exact lt_of_le_of_lt (Nat.zero_le _) h.lt_threshold

theorem extremizer (n r : ℕ) :
    ∃ G : SimpleGraph (Fin n), Admissible G r ∧ G.edgeFinset.card + 1 = eFunction n r := by
  have h := threshold_pos n r
  have hbad : ¬ Erdos600Prop n (eFunction n r - 1) r := by
    intro hp
    have := Nat.sInf_le (s := {e | Erdos600Prop n e r}) hp
    change eFunction n r ≤ _ at this
    omega
  unfold Erdos600Prop at hbad
  push Not at hbad
  obtain ⟨G, hG, hs, hb⟩ := hbad
  have ha : Admissible G r := admissible_iff.mpr fun e he => ⟨hs e he, hb e he⟩
  have := ha.lt_threshold
  exact ⟨G, ha, by omega⟩

theorem threshold_mono {s : ℕ} (hrs : r ≤ s) : eFunction n r ≤ eFunction n s := by
  obtain ⟨G, hg, he⟩ := extremizer n r
  have hh : Admissible G s := fun _ _ h => ⟨(hg h).1, (hg h).2.trans_le hrs⟩
  exact he ▸ hh.lt_threshold

theorem empty_order (r : ℕ) : eFunction 0 r = 1 := by
  obtain ⟨G, _, he⟩ := extremizer 0 r
  have h : G.edgeFinset = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e
    exact Sym2.ind (fun x _ => Fin.elim0 x) e
  simpa [h] using he.symm

end Erdos600.Structural

namespace Erdos600.Structural

variable {n r : ℕ} {G H : SimpleGraph (Fin n)} {a b x y z : Fin n}

def Light (G : SimpleGraph (Fin n)) (r : ℕ) (a b : Fin n) : Prop :=
  a ≠ b ∧ ¬ G.Adj a b ∧ (pages G a b).Nonempty ∧ (pages G a b).card ≤ r

theorem pages_swap (G : SimpleGraph (Fin n)) (a b : Fin n) :
    pages G a b = pages G b a := by ext; simp [and_comm]

theorem pages_mono (h : G ≤ H) : pages G a b ⊆ pages H a b := by
  intro z hz
  obtain ⟨hx,hy⟩ := mem_pages.mp hz
  exact mem_pages.mpr ⟨h hx,h hy⟩

theorem spine_pages :
    pages (G ⊔ edge a b) a b = pages G a b := by
  refine Subset.antisymm ?_ (pages_mono le_sup_left)
  intro z hz
  obtain ⟨hx,hy⟩ := mem_pages.mp hz
  have ha := hx.ne
  have hb := hy.ne
  simp only [sup_adj, edge_adj] at hx hy
  rw [mem_pages]
  grind

/-- A new page of a previously present edge has a unique possible tip.
The other endpoint of the old edge is a common neighbor of the new spine. -/
theorem extra_page (h : G.Adj x y)
    (hz : z ∈ pages (G ⊔ edge a b) x y \ pages G x y) :
    (z = b ∧ (x = a ∨ y = a) ∧ (x = a ∨ x ∈ pages G a b)) ∨
    (z = a ∧ (x = b ∨ y = b) ∧ (x = b ∨ x ∈ pages G a b)) := by
  obtain ⟨hp, hm⟩ := mem_sdiff.mp hz
  obtain ⟨hx,hy⟩ := mem_pages.mp hp
  have hxy := h.ne
  have hyx := h.symm
  have hzx := hx.symm
  have hzy := hy.symm
  simp only [sup_adj, edge_adj, mem_pages] at *
  grind

theorem add_page_bound (h : G.Adj x y) (hn : ¬ G.Adj a b) :
    (pages (G ⊔ edge a b) x y).card ≤ (pages G x y).card + 1 := by
  have hs : pages G x y ⊆ pages (G ⊔ edge a b) x y := pages_mono le_sup_left
  have ht : (pages (G ⊔ edge a b) x y \ pages G x y).card ≤ 1 := by
    apply card_le_one.mpr
    intro z hz w hw
    have := extra_page h hz
    have hw' := extra_page h hw
    have h' := h.symm
    grind
  have := card_sdiff_add_card_eq_card hs
  omega

/-- The excluded vertices are the only ones where previous additions may have
changed the neighborhood or the number of pages of an incident edge. -/
def Fresh (G H : SimpleGraph (Fin n)) (D : Finset (Fin n)) : Prop :=
  ∀ x ∉ D, ∀ y, (H.Adj x y ↔ G.Adj x y) ∧
    (H.Adj x y → pages H x y = pages G x y)

theorem Fresh.add {D : Finset (Fin n)} (hf : Fresh G H D) (a b : Fin n) :
    Fresh G (H ⊔ edge a b) (insert a (insert b (D ∪ pages H a b))) := by
  intro x hx y
  simp only [mem_insert, mem_union, not_or] at hx
  have ⟨hxy, hp⟩ := hf x hx.2.2.1 y
  have ht : (H ⊔ edge a b).Adj x y ↔ H.Adj x y := by
    simp [edge_adj,hx.1,hx.2.1]
  refine ⟨ht.trans hxy, fun h => ?_⟩
  rw [← hp (ht.mp h)]
  refine Subset.antisymm ?_ (pages_mono le_sup_left)
  intro z hz
  by_contra hn
  have he := extra_page (ht.mp h) (mem_sdiff.mpr ⟨hz,hn⟩)
  grind

theorem Fresh.light {D : Finset (Fin n)} (hf : Fresh G H D) (ha : a ∉ D) (hb : b ∉ D)
    (hl : Light G r a b) : Light H r a b := by
  have h : pages H a b = pages G a b := by
    ext z
    simp only [mem_pages, (hf a ha z).1, (hf b hb z).1]
  simpa only [Light, h, (hf a ha b).1] using hl

theorem add_light {D : Finset (Fin n)} (hg : Admissible G r) (hh : Admissible H (r+1))
    (hf : Fresh G H D) (ha : a ∉ D) (hb : b ∉ D) (hl : Light H r a b) :
    Admissible (H ⊔ edge a b) (r+1) := by
  intro x y he
  rcases (sup_adj _ _ _ _).mp he with h | h
  · have hs : pages H x y ⊆ pages (H ⊔ edge a b) x y := pages_mono le_sup_left
    refine ⟨(hh h).1.mono hs, ?_⟩
    by_cases hn : pages (H ⊔ edge a b) x y ⊆ pages H x y
    · exact lt_of_le_of_lt (card_le_card hn) (hh h).2
    obtain ⟨z,hz,hm⟩ := not_subset.mp hn
    have he' := extra_page h (mem_sdiff.mpr ⟨hz,hm⟩)
    have hxy : x ∉ D ∨ y ∉ D := by grind
    have hlt : (pages H x y).card < r := by
      rcases hxy with hx | hy
      · rw [(hf x hx y).2 h]
        exact (hg ((hf x hx y).1.mp h)).2
      · rw [pages_swap, (hf y hy x).2 h.symm]
        exact (hg ((hf y hy x).1.mp h.symm)).2
    exact (add_page_bound h hl.2.1).trans_lt (Nat.succ_lt_succ hlt)
  · rcases (edge_adj _ _ _ _).mp h with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩
    · rw [spine_pages]
      exact ⟨hl.2.2.1,Nat.lt_succ_of_le hl.2.2.2⟩
    · rw [pages_swap,spine_pages]
      exact ⟨hl.2.2.1,Nat.lt_succ_of_le hl.2.2.2⟩

end Erdos600.Structural

namespace Erdos600.Structural

variable {n r k : ℕ} {G : SimpleGraph (Fin n)}

/-- A transversal of the light nonedges. Codegrees refer to the full graph. -/
def Covers (G : SimpleGraph (Fin n)) (r : ℕ) (D : Finset (Fin n)) : Prop :=
  ∀ ⦃a b⦄, Light G r a b → a ∈ D ∨ b ∈ D

theorem edge_step {a b : Fin n} (hn : ¬ G.Adj a b) (hne : a ≠ b) :
    (G ⊔ edge a b).edgeFinset.card = G.edgeFinset.card + 1 := by
  have he : (G ⊔ edge a b).edgeFinset = insert s(a,b) G.edgeFinset := by
    ext e
    simp only [mem_edgeFinset,mem_insert,edgeSet_sup,edgeSet_edge_of_ne hne,
      Set.mem_union,Set.mem_singleton_iff,or_comm]
  rw [he,card_insert_of_notMem (by simpa using hn)]

theorem pack_or_cover (hg : Admissible G r) (k : ℕ) :
    (∃ H : SimpleGraph (Fin n), ∃ D : Finset (Fin n),
      Admissible H (r+1) ∧ Fresh G H D ∧ H.edgeFinset.card = G.edgeFinset.card + k ∧
      D.card ≤ (r+2)*k) ∨
    (∃ D : Finset (Fin n), Covers G r D ∧ D.card ≤ (r+2)*(k-1)) := by
  induction k with
  | zero =>
    exact .inl ⟨G, ∅, fun _ _ h => ⟨(hg h).1, (hg h).2.trans (Nat.lt_succ_self _)⟩,
      fun _ _ _ => ⟨Iff.rfl,fun _ => rfl⟩, by simp, by simp⟩
  | succ k ih =>
    rcases ih with ⟨H,D,hh,hf,he,hd⟩ | ⟨D,hc,hd⟩
    · by_cases hc : Covers G r D
      · exact .inr ⟨D,hc,hd⟩
      unfold Covers at hc
      push Not at hc
      obtain ⟨a,b,hl,ha,hb⟩ := hc
      have hl' := hf.light ha hb hl
      refine .inl ⟨H ⊔ edge a b, _, add_light hg hh hf ha hb hl',
        hf.add a b, ?_, ?_⟩
      · rw [Nat.add_succ, ← he]
        convert! edge_step hl'.2.1 hl'.1 using 2
        congr 1; exact Subsingleton.elim _ _
      · have h₁ := card_insert_le a (insert b (D ∪ pages H a b))
        have h₂ := card_insert_le b (D ∪ pages H a b)
        have h₃ := card_union_le D (pages H a b)
        have h₄ := hl'.2.2.2
        rw [Nat.mul_succ]
        omega
    · exact .inr ⟨D,hc,hd.trans (Nat.mul_le_mul_left _ (by omega))⟩

theorem cover_of_small_gap (hg : Admissible G r)
    (he : G.edgeFinset.card + 1 = eFunction n r)
    (hk : eFunction n (r+1) < eFunction n r + k) :
    ∃ D : Finset (Fin n), Covers G r D ∧ D.card ≤ (r+2)*(k-1) := by
  rcases pack_or_cover hg k with ⟨H,_,hh,_,hh',_⟩ | h
  · have := hh.lt_threshold
    omega
  · exact h

theorem gap_of_no_cover (hg : Admissible G r)
    (he : G.edgeFinset.card + 1 = eFunction n r)
    (hk : ∀ D : Finset (Fin n), D.card ≤ (r+2)*(k-1) → ¬ Covers G r D) :
    eFunction n r + k ≤ eFunction n (r+1) := by
  by_contra! h
  obtain ⟨D,hc,hd⟩ := cover_of_small_gap hg he h
  exact hk D hd hc

theorem divergence_of_no_cover
    (h : ∀ k : ℕ, ∀ᶠ n in atTop, ∃ G : SimpleGraph (Fin n),
      Admissible G r ∧ G.edgeFinset.card + 1 = eFunction n r ∧
      ∀ D : Finset (Fin n), D.card ≤ (r+2)*(k-1) → ¬ Covers G r D) :
    Tendsto (fun n ↦ (eFunction n (r+1) : ℝ) - (eFunction n r : ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨k,hk⟩ := exists_nat_gt b
  filter_upwards [h k] with n hn
  obtain ⟨G,hg,he,hd⟩ := hn
  refine hk.le.trans (le_sub_iff_add_le.mpr ?_)
  rw [add_comm]
  exact_mod_cast gap_of_no_cover hg he hd

end Erdos600.Structural

namespace Erdos600.Structural

variable {n r : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n} {Y : Finset (Fin n)}

/-- Insert all spokes from x to Y. -/
def spokes (G : SimpleGraph (Fin n)) (x : Fin n) (Y : Finset (Fin n)) :
    SimpleGraph (Fin n) where
  Adj a b := G.Adj a b ∨ (a = x ∧ b ∈ Y ∨ b = x ∧ a ∈ Y) ∧ a ≠ b
  symm := by
    constructor
    intro a b h
    exact h.elim (fun h => .inl h.symm) (fun h => .inr ⟨h.1.symm,h.2.symm⟩)
  loopless := by constructor; intro a h; exact h.elim (fun h => h.ne rfl) (fun h => h.2 rfl)

theorem spokes_adj {a b : Fin n} : (spokes G x Y).Adj a b ↔
    G.Adj a b ∨ (a = x ∧ b ∈ Y ∨ b = x ∧ a ∈ Y) ∧ a ≠ b := Iff.rfl

theorem spokes_card (hy : ∀ a ∈ Y, x ≠ a ∧ ¬ G.Adj x a) :
    (spokes G x Y).edgeFinset.card = G.edgeFinset.card + Y.card := by
  induction Y using Finset.induction_on with
  | empty =>
    have : spokes G x ∅ = G := by ext; simp [spokes_adj]
    rw [this, card_empty, Nat.add_zero]
  | @insert a s ha ih =>
    obtain ⟨hne,hn⟩ := hy a (mem_insert_self ..)
    have h' : ¬ (spokes G x s).Adj x a := by simp [spokes_adj, hn, ha, hne.symm]
    have h : spokes G x (insert a s) = spokes G x s ⊔ edge x a := by
      ext u v
      simp only [spokes_adj, mem_insert, sup_adj, edge_adj]
      grind
    rw [h, card_insert_of_notMem ha, Nat.add_succ, ← ih (fun b hb => hy b (mem_insert_of_mem hb))]
    convert! edge_step h' hne using 2
    congr 1; exact Subsingleton.elim _ _

/-- Every new leaf has between one and r old common neighbors with the center.
Each old neighbor of the center can support at most one new spoke. -/
structure Fan (G : SimpleGraph (Fin n)) (r : ℕ) (x : Fin n) (Y : Finset (Fin n)) : Prop where
  light : ∀ a ∈ Y, Light G r x a
  independent : ∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b
  capacity : ∀ z, G.Adj x z → ∀ a ∈ Y, G.Adj z a → ∀ b ∈ Y, G.Adj z b → a = b

theorem Fan.center (f : Fan G r x Y) (hg : Admissible G r)
    (hy : (spokes G x Y).Adj x y) :
    (pages (spokes G x Y) x y).Nonempty ∧ (pages (spokes G x Y) x y).card < r+1 := by
  have hs : pages G x y ⊆ pages (spokes G x Y) x y :=
    pages_mono (fun _ _ h => Or.inl h)
  have he : ∀ z ∈ pages (spokes G x Y) x y \ pages G x y, z ∈ Y ∧ G.Adj y z := by
    intro z hz
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hz
    obtain ⟨hxz,hyz⟩ := mem_pages.mp hp
    have := hy.ne
    have := hxz.ne
    simp only [spokes_adj,mem_pages] at hxz hyz hn
    grind
  by_cases h : G.Adj x y
  · have h1 : (pages (spokes G x Y) x y \ pages G x y).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      exact f.capacity y h a (he a ha).1 (he a ha).2 b (he b hb).1 (he b hb).2
    have h2 := card_sdiff_add_card_eq_card hs
    have h3 := (hg h).2
    exact ⟨(hg h).1.mono hs,by omega⟩
  · have hmem : y ∈ Y := by
      rw [spokes_adj] at hy
      grind
    have hsub : pages (spokes G x Y) x y ⊆ pages G x y := by
      intro z hz
      by_contra hn
      have hh := he z (mem_sdiff.mpr ⟨hz,hn⟩)
      exact f.independent y hmem z hh.1 hh.2
    have h' := (f.light y hmem).2.2
    exact ⟨h'.1.mono hs,Nat.lt_succ_of_le ((card_le_card hsub).trans h'.2)⟩

theorem Fan.admissible (f : Fan G r x Y) (hg : Admissible G r) :
    Admissible (spokes G x Y) (r+1) := by
  intro a b h
  by_cases ha : a = x
  · subst a
    exact f.center hg h
  by_cases hb : b = x
  · subst b
    rw [pages_swap]
    exact f.center hg h.symm
  have horig : G.Adj a b := by simpa [spokes_adj,ha,hb] using h
  have hs : pages G a b ⊆ pages (spokes G x Y) a b := pages_mono (fun _ _ he => Or.inl he)
  have hsub : pages (spokes G x Y) a b ⊆ insert x (pages G a b) := by
    intro z hz
    simp only [mem_insert, mem_pages, spokes_adj] at *
    grind
  refine ⟨(hg horig).1.mono hs, ?_⟩
  exact ((card_le_card hsub).trans (card_insert_le _ _)).trans_lt (Nat.succ_lt_succ (hg horig).2)

theorem Fan.gain (f : Fan G r x Y) (hg : Admissible G r) :
    G.edgeFinset.card + Y.card < eFunction n (r+1) := by
  rw [← spokes_card (G := G) (x := x) (Y := Y) (fun a h =>
    ⟨(f.light a h).1,(f.light a h).2.1⟩)]
  exact (f.admissible hg).lt_threshold

end Erdos600.Structural

/-! ## Vertex replacement at fixed order -/

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

variable {n r : ℕ} {G : SimpleGraph (Fin n)} {D C : Finset (Fin n)}

noncomputable def redirect (e : D ≃ C) (x : Fin n) : Fin n :=
  if h : x ∈ D then (e ⟨x,h⟩).val else x

theorem redirect_sum (e : D ≃ C) (F : Fin n → ℤ) :
    ∑ x, F (redirect e x) = ∑ x, F x + ∑ x ∈ C, F x - ∑ x ∈ D, F x := by
  have he : ∑ x ∈ D, F (redirect e x) = ∑ x ∈ C, F x := by
    rw [← sum_attach, ← sum_attach C]
    apply Fintype.sum_equiv e
    intro x
    simp [redirect,x.property]
  have ho : ∑ x ∈ Dᶜ, F (redirect e x) = ∑ x ∈ Dᶜ, F x := by
    apply sum_congr rfl
    intro x hx
    simp [redirect, mem_compl.mp hx]
  rw [← sum_add_sum_compl D, he, ho, ← sum_add_sum_compl D F]
  abel

theorem card_preimage (e : D ≃ C) (S : Finset (Fin n)) :
    ((univ.filter fun x => redirect e x ∈ S).card : ℤ)
      = S.card + ((S ∩ C).card : ℤ) - (S ∩ D).card := by
  have h := redirect_sum e (fun x => if x ∈ S then 1 else 0)
  simpa only [sum_boole, filter_mem_eq_inter,
    univ_inter, inter_univ, inter_comm] using h


theorem redirect_pages (e : D ≃ C) (x y : Fin n) :
    ((pages (G.comap (redirect e)) x y).card : ℤ) =
      let P := pages G (redirect e x) (redirect e y)
      (P.card : ℤ) + (P ∩ C).card - (P ∩ D).card := by
  have hp : pages (G.comap (redirect e)) x y =
      univ.filter (fun z => redirect e z ∈ pages G (redirect e x) (redirect e y)) := by
    ext z
    simp [comap_adj]
  rw [hp]
  exact card_preimage e _

def Survives (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → x ∉ D → y ∉ D → ∃ z ∈ pages G x y, z ∉ D

def Thin (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → (pages G x y ∩ C).card ≤ 1

theorem admissible_redirect (e : D ≃ C) (hd : Disjoint D C) (hg : Admissible G r)
    (hs : Survives G D) (ht : Thin G C) : Admissible (G.comap (redirect e)) (r+1) := by
  have hout : ∀ a, redirect e a ∉ D := by
    intro a
    unfold redirect
    split
    · exact disjoint_left.mp hd.symm (Subtype.property _)
    · assumption
  intro x y he
  have h := comap_adj.mp he
  obtain ⟨z,hz,hzd⟩ := hs h (hout x) (hout y)
  constructor
  · exact ⟨z,by simpa only [mem_pages,comap_adj,show redirect e z = z by simp [redirect,hzd]]
      using mem_pages.mp hz⟩
  · have a := (hg h).2
    have b := ht h
    have c := redirect_pages (G := G) e x y
    dsimp only at c
    omega

noncomputable def entry (G : SimpleGraph (Fin n)) (x y : Fin n) : ℤ :=
  if G.Adj x y then 1 else 0

noncomputable def mass (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) : ℤ :=
  ∑ x ∈ A, ∑ y ∈ B, entry G x y

theorem mass_swap (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    mass G A B = mass G B A := by
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  exact if_congr (G.adj_comm _ _) rfl rfl

theorem mass_degree (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    mass G A univ = ∑ x ∈ A, (G.degree x : ℤ) := by
  apply sum_congr rfl
  intro x _
  have hx : univ.filter (G.Adj x) = G.neighborFinset x := by ext; simp
  simp only [entry,sum_boole,hx,card_neighborFinset_eq_degree]

theorem mass_edges (G : SimpleGraph (Fin n)) :
    mass G univ univ = 2 * (G.edgeFinset.card : ℤ) := by
  rw [mass_degree]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

theorem redirect_mass (G : SimpleGraph (Fin n)) (e : D ≃ C) :
    mass (G.comap (redirect e)) univ univ =
      mass G univ univ + 2 * (mass G C univ - mass G D univ)
      + mass G C C + mass G D D - 2 * mass G D C := by
  have hrow (x : Fin n) : (∑ y, entry (G.comap (redirect e)) x y) =
      ∑ y, entry G (redirect e x) (redirect e y) := by
    apply sum_congr rfl
    intro y _
    exact if_congr comap_adj rfl rfl
  have hcol (A : Finset (Fin n)) :
      (∑ x ∈ A, ∑ y, entry G x (redirect e y)) =
        mass G A univ + mass G A C - mass G A D := by
    simp_rw [redirect_sum e (entry G _), sum_sub_distrib, sum_add_distrib]
    rfl
  unfold mass at *
  simp_rw [hrow]
  rw [redirect_sum e (fun x => ∑ y, entry G x (redirect e y)), hcol, hcol, hcol]
  change mass G univ univ + mass G univ C - mass G univ D +
      (mass G C univ + mass G C C - mass G C D) -
      (mass G D univ + mass G D C - mass G D D) = _
  rw [mass_swap G univ C, mass_swap G univ D, mass_swap G C D]
  unfold mass
  ring


theorem trade_gain {k : ℕ} (hg : Admissible G r)
    (he : G.edgeFinset.card + 1 = eFunction n r)
    (hd : Disjoint D C) (hs : Survives G D) (ht : Thin G C)
    (hc : D.card = C.card)
    (hgain : 2 * (k : ℤ) ≤ 2 * (mass G C univ - mass G D univ)
      + mass G C C + mass G D D - 2 * mass G D C) :
    eFunction n r + k ≤ eFunction n (r+1) := by
  let e := equivOfCardEq hc
  have ha := (admissible_redirect e hd hg hs ht).lt_threshold
  have hm := redirect_mass G e
  rw [mass_edges, mass_edges] at hm
  omega

theorem mass_nonneg (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    0 ≤ mass G A B := by
  apply sum_nonneg
  intro x _
  apply sum_nonneg
  intro y _
  unfold entry
  split <;> decide

theorem trade_of_dominance {k : ℕ} (hg : Admissible G r)
    (he : G.edgeFinset.card + 1 = eFunction n r)
    (hd : Disjoint D C) (hs : Survives G D) (ht : Thin G C)
    (hc : D.card = C.card)
    (hcross : ∀ x ∈ D, ∀ y ∈ C, ¬ G.Adj x y)
    (hdom : ∀ x ∈ D, ∀ y ∈ C, G.degree x ≤ G.degree y)
    (hsize : 2*k ≤ D.card) (hpair : ∀ x ∈ D, ∃ y ∈ D, G.Adj x y) :
    eFunction n r + k ≤ eFunction n (r+1) := by
  have hn : mass G D C = 0 := by
    exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => by simp [entry,hcross x hx y hy]
  have hl : mass G D univ ≤ mass G C univ := by
    rw [mass_degree,mass_degree, ← sum_attach, ← sum_attach C]
    let e := equivOfCardEq hc
    change (∑ x : D, (G.degree x.val : ℤ)) ≤ ∑ y : C, (G.degree y.val : ℤ)
    rw [← Fintype.sum_equiv e (fun x => (G.degree (e x).val : ℤ))
      (fun y => (G.degree y.val : ℤ)) (fun _ => rfl)]
    apply sum_le_sum
    intro x _
    exact_mod_cast hdom x x.property (e x) (e x).property
  have hm : (D.card : ℤ) ≤ mass G D D := by
    have hi : ∑ _x ∈ D, (1 : ℤ) = D.card := by simp
    rw [← hi]
    apply sum_le_sum
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hpair x hx
    simp only [entry,sum_boole]
    exact_mod_cast card_pos.mpr (show (D.filter (G.Adj x)).Nonempty from
      ⟨y,mem_filter.mpr ⟨hy,hxy⟩⟩)
  have := mass_nonneg G C C
  apply trade_gain hg he hd hs ht hc
  omega

end Erdos600.Structural

/-! ## Packing deletion sets and choosing clones -/

open Finset SimpleGraph
open scoped Classical

namespace Erdos600.Structural

variable {n r d : ℕ} {G : SimpleGraph (Fin n)} {D C U : Finset (Fin n)} {x y : Fin n}

noncomputable def zone (G : SimpleGraph (Fin n)) (x : Fin n) : Finset (Fin n) :=
  insert x (G.neighborFinset x ∪
    (G.neighborFinset x).biUnion fun a => (pages G x a).biUnion fun b => pages G a b)

theorem self_zone (G : SimpleGraph (Fin n)) (x : Fin n) : x ∈ zone G x :=
  mem_insert_self ..

theorem adj_zone (h : G.Adj x y) : y ∈ zone G x :=
  mem_insert_of_mem (mem_union_left _ ((G.mem_neighborFinset x y).mpr h))

theorem shared_zone {a b : Fin n} (hab : G.Adj a b)
    (hx : x ∈ pages G a b) (hy : y ∈ pages G a b) : y ∈ zone G x := by
  obtain ⟨ha,hb⟩ := mem_pages.mp hx
  exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
    ⟨a,(G.mem_neighborFinset x a).mpr ha.symm,
      mem_biUnion.mpr ⟨b,mem_pages.mpr ⟨hb.symm,hab⟩,hy⟩⟩))

theorem union_bound {α β : Type} [DecidableEq β] {s : Finset α} {f : α → Finset β} {m : ℕ}
    (h : ∀ x ∈ s, (f x).card ≤ m) : (s.biUnion f).card ≤ s.card * m := by
  exact card_biUnion_le_card_mul s f m h

theorem zone_bound (hg : Admissible G r) (hd : ∀ x, G.degree x ≤ d) (x : Fin n) :
    (zone G x).card ≤ 1 + d + d*(r*r) := by
  unfold zone
  refine (card_insert_le _ _).trans ?_
  have h := hd x
  rw [← card_neighborFinset_eq_degree] at h
  rw [show 1 + d + d*(r*r) = d + d*(r*r) + 1 by omega]
  apply Nat.add_le_add_right
  refine (card_union_le _ _).trans (Nat.add_le_add h ?_)
  refine (union_bound (m := r*r) ?_).trans (Nat.mul_le_mul_right _ h)
  intro a ha
  have ha' := (G.mem_neighborFinset x a).mp ha
  refine (union_bound (m := r) ?_).trans (Nat.mul_le_mul_right _ (hg ha').2.le)
  intro b hb
  exact (hg (mem_pages.mp hb).2).2.le

def Safe (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  Survives G S ∧ ∀ x ∈ S, ∃ y ∈ S, G.Adj x y

theorem Safe.union {S T : Finset (Fin n)} (hs : Safe G S) (ht : Safe G T)
    (hf : ∀ x ∈ S, ∀ y ∈ T, y ∉ zone G x) : Safe G (S ∪ T) := by
  constructor
  · intro a b hab ha hb
    simp only [mem_union,not_or] at ha hb
    obtain ⟨x,hx,hxs⟩ := hs.1 hab ha.1 hb.1
    obtain ⟨y,hy,hyt⟩ := ht.1 hab ha.2 hb.2
    by_cases hxt : x ∈ T
    · have hys : y ∉ S := fun hys => hf y hys x hxt (shared_zone hab hy hx)
      exact ⟨y, hy, by simp [hys,hyt]⟩
    exact ⟨x,hx,by simp [hxs,hxt]⟩
  · intro a ha
    rcases mem_union.mp ha with h | h
    · obtain ⟨b,hb,hab⟩ := hs.2 a h
      exact ⟨b,mem_union_left _ hb,hab⟩
    obtain ⟨b,hb,hab⟩ := ht.2 a h
    exact ⟨b,mem_union_right _ hb,hab⟩


def Protected (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) : Prop :=
  ∀ ⦃a b⦄, G.Adj a b → (pages G a b).card = 1 → pages G a b ⊆ U

theorem page_two {a b : Fin n} {S : Finset (Fin n)} (hg : Admissible G r)
    (hu : Protected G U) (hd : Disjoint U S) (h : G.Adj a b) (hp : pages G a b ⊆ S) :
    1 < (pages G a b).card := by
  obtain ⟨z,hz⟩ := (hg h).1
  have hn : (pages G a b).card ≠ 1 := fun he => disjoint_left.mp hd (hu h he hz) (hp hz)
  have := card_pos.mpr (hg h).1
  omega

noncomputable def book (G : SimpleGraph (Fin n)) : Sym2 (Fin n) → Finset (Fin n) :=
  Sym2.lift ⟨pages G,pages_swap G⟩

@[simp] theorem book_pair (G : SimpleGraph (Fin n)) (x y : Fin n) :
    book G s(x,y) = pages G x y := rfl

theorem pair_or_charge (hg : Admissible G r) (hu : Protected G U)
    (hxy : G.Adj x y) (hx : x ∉ U) (hy : y ∉ U) :
    Safe G {x,y} ∨ ∃ e ∈ G.edgeFinset, book G e = {x,y} := by
  by_cases hs : Survives G {x,y}
  · left
    refine ⟨hs, ?_⟩
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨y,by simp,hxy⟩
    exact ⟨x,by simp,hxy.symm⟩
  right
  unfold Survives at hs
  push Not at hs
  obtain ⟨a,b,hab,_,_,hp⟩ := hs
  have hd : Disjoint U ({x,y} : Finset (Fin n)) := by
    simp [hx,hy]
  have ht := page_two hg hu hd hab (show pages G a b ⊆ {x,y} from fun _ hz => hp _ hz)
  exact ⟨s(a,b),mem_edgeFinset.mpr hab,eq_of_subset_of_card_le
    (show pages G a b ⊆ {x,y} from fun _ hz => hp _ hz) (by simp [hxy.ne]; omega)⟩

theorem safe_triple {S : Finset (Fin n)} (hg : Admissible G r) (hu : Protected G U)
    (hd : Disjoint U S) (hc : S.card = 3)
    (ht : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b ∧ (pages G a b).card ≤ 2) :
    Safe G S := by
  constructor
  · intro a b hab ha hb
    by_contra! h
    have hp : pages G a b ⊆ S := fun _ hz => h _ hz
    obtain ⟨u,hu',v,hv',hne⟩ := one_lt_card.mp (page_two hg hu hd hab hp)
    obtain ⟨w,hw,hwn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({u,v} : Finset (Fin n)).card < S.card by simp [hc,hne])
    have hwu : w ≠ u := fun h => hwn (by simp [h])
    have hwv : w ≠ v := fun h => hwn (by simp [h])
    have ha' : a ∈ pages G u v := mem_pages.mpr
      ⟨(mem_pages.mp hu').1.symm,(mem_pages.mp hv').1.symm⟩
    have hb' : b ∈ pages G u v := mem_pages.mpr
      ⟨(mem_pages.mp hu').2.symm,(mem_pages.mp hv').2.symm⟩
    have hw' : w ∈ pages G u v := mem_pages.mpr
      ⟨(ht _ (hp hu') _ hw hwu.symm).1,(ht _ (hp hv') _ hw hwv.symm).1⟩
    have hl := (card_le_card (show ({a,b,w} : Finset (Fin n)) ⊆ pages G u v by
      intro i hi; simp only [mem_insert,mem_singleton] at hi; grind)).trans (ht _ (hp hu') _ (hp hv') hne).2
    have haw : a ≠ w := fun h => ha (h ▸ hw)
    have hbw : b ≠ w := fun h => hb (h ▸ hw)
    simp [hab.ne,haw,hbw] at hl
  · intro a ha
    obtain ⟨b,hb,hne⟩ := exists_mem_notMem_of_card_lt_card
      (show ({a} : Finset (Fin n)).card < S.card by simp [hc])
    exact ⟨b,hb,(ht a ha b hb (by simpa [eq_comm] using hne)).1⟩


noncomputable def footprint (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :=
  insert e (e.toFinset.biUnion fun a => (book G e).image fun b => s(a,b))

theorem footprint_bound (hg : Admissible G r) {e : Sym2 (Fin n)} (he : e ∈ G.edgeFinset) :
    (footprint G e).card ≤ 2*r+1 := by
  induction e using Sym2.ind with
  | h x y =>
    have h : G.Adj x y := mem_edgeFinset.mp he
    unfold footprint
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    refine (union_bound (m := r) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro a ha
      exact card_image_le.trans (hg h).2.le
    · simp [Sym2.toFinset_mk_eq,h.ne]

theorem footprint_member {a b c : Fin n} (hac : G.Adj a c) (hbc : G.Adj b c) :
    s(a,c) ∈ footprint G s(a,b) := by
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨a,by simp,
    mem_image.mpr ⟨c,mem_pages.mpr ⟨hac,hbc⟩,rfl⟩⟩)

theorem clean_triangle (hg : Admissible G r) (F : Finset (Sym2 (Fin n)))
    (hf : F ⊆ G.edgeFinset) (hm : F.card * (2*r+1) < G.edgeFinset.card) :
    ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
        s(a,b) ∉ F ∧ s(a,c) ∉ F ∧ s(b,c) ∉ F := by
  have hc : (F.biUnion (footprint G)).card < G.edgeFinset.card :=
    lt_of_le_of_lt (union_bound fun _ he => footprint_bound hg (hf he)) hm
  obtain ⟨e,he,hne⟩ := exists_mem_notMem_of_card_lt_card hc
  induction e using Sym2.ind with
  | h a b =>
    have h : G.Adj a b := mem_edgeFinset.mp he
    obtain ⟨c,hc⟩ := (hg h).1
    obtain ⟨hac,hbc⟩ := mem_pages.mp hc
    refine ⟨a,b,c,h,hac,hbc,?_,?_,?_⟩
    · exact fun h => hne (mem_biUnion.mpr ⟨_,h,mem_insert_self ..⟩)
    · exact fun h' => hne (mem_biUnion.mpr ⟨_,h',footprint_member h hbc.symm⟩)
    · intro h'
      apply hne
      rw [Sym2.eq_swap]
      exact mem_biUnion.mpr ⟨_,h',footprint_member h.symm hac.symm⟩


theorem block (hg : Admissible G r) (hd : ∀ x, G.degree x ≤ d)
    (hu : Protected G U)
    (hm : (U.card*d + U.card*d)*(2*r+1) < G.edgeFinset.card) :
    ∃ S, Disjoint U S ∧ Safe G S ∧ 2 ≤ S.card ∧ S.card ≤ 3 := by
  let I := U.biUnion fun x => G.incidenceFinset x
  have hi : I.card ≤ U.card*d := by
    apply union_bound
    intro x _
    rw [card_incidenceFinset_eq_degree]
    exact hd x
  have hit {a b} (hab : G.Adj a b) (h : s(a,b) ∉ I) : a ∉ U ∧ b ∉ U := by
    constructor
    · exact fun ha => h (mem_biUnion.mpr
        ⟨a,ha,mem_incidenceFinset.mpr ((G.mem_incidenceSet _ _).mpr hab)⟩)
    · intro hb
      apply h
      rw [Sym2.eq_swap]
      exact mem_biUnion.mpr ⟨b,hb,mem_incidenceFinset.mpr ((G.mem_incidenceSet _ _).mpr hab.symm)⟩
  let B := G.edgeFinset.filter fun e => (book G e).card = 2
  by_cases hp : ∃ a b, G.Adj a b ∧ a ∉ U ∧ b ∉ U ∧ Safe G {a,b}
  · obtain ⟨a,b,hab,ha,hb,hs⟩ := hp
    exact ⟨{a,b},by simp [ha,hb],hs,by simp [hab.ne],by simp [hab.ne]⟩
  have hcount : (G.edgeFinset \ I).card ≤ B.card := by
    have hinj : Function.Injective (Sym2.toFinset (α := Fin n)) := by
      intro e f hef
      apply Sym2.ext
      intro x
      rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, hef]
    rw [← card_image_of_injective (G.edgeFinset \ I) hinj]
    refine le_trans (card_le_card ?_) (card_image_le (s := B) (f := book G))
    apply image_subset_iff.mpr
    intro e
    induction e using Sym2.ind with
    | h a b =>
      intro he
      obtain ⟨he,hni⟩ := mem_sdiff.mp he
      have hab : G.Adj a b := mem_edgeFinset.mp he
      obtain ⟨ha,hb⟩ := hit hab hni
      rcases pair_or_charge hg hu hab ha hb with hs | ⟨f,hf,hbook⟩
      · exact (hp ⟨a,b,hab,ha,hb,hs⟩).elim
      exact mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,by simp [hbook,hab.ne]⟩,
        by simp [hbook,Sym2.toFinset_mk_eq]⟩
  have hb : B ⊆ G.edgeFinset := filter_subset ..
  have hbad : (G.edgeFinset \ B).card ≤ U.card*d := by
    have := le_card_sdiff I G.edgeFinset
    have := card_sdiff_add_card_eq_card hb
    omega
  let F := (G.edgeFinset ∩ I) ∪ (G.edgeFinset \ B)
  have hf : F ⊆ G.edgeFinset := union_subset inter_subset_left sdiff_subset
  have ht : F.card ≤ U.card*d + U.card*d :=
    (card_union_le _ _).trans (Nat.add_le_add
      ((card_le_card inter_subset_right).trans hi) hbad)
  obtain ⟨a,b,c,hab,hac,hbc,h₁,h₂,h₃⟩ :=
    clean_triangle hg F hf (lt_of_le_of_lt (Nat.mul_le_mul_right _ ht) hm)
  have good {a b} (h : G.Adj a b) (hn : s(a,b) ∉ F) :
      a ∉ U ∧ b ∉ U ∧ (pages G a b).card = 2 := by
    have he : s(a,b) ∈ G.edgeFinset := mem_edgeFinset.mpr h
    have hni : s(a,b) ∉ I := fun hi => hn (mem_union_left _ (mem_inter.mpr ⟨he,hi⟩))
    obtain ⟨ha,hb⟩ := hit h hni
    have hm : s(a,b) ∈ B := by
      by_contra h'
      exact hn (mem_union_right _ (mem_sdiff.mpr ⟨he,h'⟩))
    exact ⟨ha,hb,(mem_filter.mp hm).2⟩
  obtain ⟨ha,hb',hlab⟩ := good hab h₁
  obtain ⟨_,hc,hlac⟩ := good hac h₂
  have hlbc := (good hbc h₃).2.2
  have hd' : Disjoint U ({a,b,c} : Finset (Fin n)) := by simp [ha,hb',hc]
  have hcard : ({a,b,c} : Finset (Fin n)).card = 3 := by simp [hab.ne,hac.ne,hbc.ne]
  refine ⟨_,hd',safe_triple hg hu hd' hcard ?_,by omega,by omega⟩
  intro u hu' v hv' hne
  have hba := hab.symm
  have hca := hac.symm
  have hcb := hbc.symm
  have h₄ := pages_swap G a b
  have h₅ := pages_swap G a c
  have h₆ := pages_swap G b c
  simp only [mem_insert,mem_singleton] at hu' hv'
  grind


theorem Protected.mono {V : Finset (Fin n)} (h : Protected G U) (hs : U ⊆ V) :
    Protected G V := fun _ _ hab he => (h hab he).trans hs

theorem zone_subset (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    S ⊆ S.biUnion (zone G) := fun x hx => mem_biUnion.mpr ⟨x,hx,self_zone ..⟩

theorem pack_blocks (hg : Admissible G r) (hd : ∀ x, G.degree x ≤ d)
    (hu : Protected G U) (k : ℕ)
    (hm : 2 * (U.card + 3*k*(1+d+d*(r*r))) * d * (2*r+1) < G.edgeFinset.card) :
    ∃ D, Disjoint U D ∧ Safe G D ∧ 2*k ≤ D.card ∧ D.card ≤ 3*k := by
  induction k with
  | zero =>
    refine ⟨∅,by simp,⟨?_,by simp⟩,by simp,by simp⟩
    intro x y he _ _
    obtain ⟨z,hz⟩ := (hg he).1
    exact ⟨z,hz,by simp⟩
  | succ k ih =>
    obtain ⟨S,hs,hS,hlo,hhi⟩ := ih (lt_of_le_of_lt (by gcongr; omega) hm)
    let V := U ∪ S.biUnion (zone G)
    have hv : V.card ≤ U.card + 3*k*(1+d+d*(r*r)) := by
      refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      exact (union_bound (fun x _ => zone_bound hg hd x)).trans (Nat.mul_le_mul_right _ hhi)
    have hv' : (V.card*d+V.card*d)*(2*r+1) < G.edgeFinset.card := by
      rw [← two_mul,← mul_assoc]
      apply lt_of_le_of_lt _ hm
      gcongr
      exact hv.trans (by gcongr; omega)
    obtain ⟨T,ht,hT,hl,hh⟩ := block hg hd (hu.mono (show U ⊆ V from subset_union_left)) hv'
    have hst : Disjoint S T := Disjoint.mono_left
      ((zone_subset G S).trans (show _ ⊆ V from subset_union_right)) ht
    have hut : Disjoint U T := Disjoint.mono_left subset_union_left ht
    have hf : ∀ x ∈ S, ∀ y ∈ T, y ∉ zone G x := by
      intro x hx y hy hz
      exact Finset.disjoint_left.mp ht (mem_union_right _ (mem_biUnion.mpr ⟨x,hx,hz⟩)) hy
    refine ⟨S ∪ T, Finset.disjoint_union_right.mpr ⟨hs,hut⟩, hS.union hT hf, ?_, ?_⟩ <;>
      rw [card_union_of_disjoint hst] <;> omega

theorem choose_clones (hg : Admissible G r) (hd : ∀ x, G.degree x ≤ d)
    (k : ℕ) (hn : k * (1+d+d*(r*r)) < n) :
    ∃ C : Finset (Fin n), C.card = k ∧ Thin G C ∧
      ∀ x ∉ C.biUnion (zone G), ∀ y ∈ C, G.degree x ≤ G.degree y := by
  induction k with
  | zero => exact ⟨∅,rfl,fun _ _ _ => by simp,by simp⟩
  | succ k ih =>
    obtain ⟨C,hc,ht,hdom⟩ := ih (lt_of_le_of_lt (by gcongr; omega) hn)
    let Z := C.biUnion (zone G)
    have hz : Z.card ≤ k*(1+d+d*(r*r)) :=
      (union_bound (fun x _ => zone_bound hg hd x)).trans (by rw [hc])
    have hne : (Zᶜ : Finset (Fin n)).Nonempty := by
      rw [← card_pos,card_compl,Fintype.card_fin]
      rw [Nat.succ_mul] at hn
      omega
    obtain ⟨x,hx,hmax⟩ := exists_max_image _ (fun v => G.degree v) hne
    have hxz := mem_compl.mp hx
    have hxc : x ∉ C := fun h => hxz (zone_subset G C h)
    refine ⟨insert x C,by rw [card_insert_of_notMem hxc,hc],?_,?_⟩
    · intro a b hab
      apply card_le_one.mpr
      intro u hu₀ v hv₀
      obtain ⟨hu,hu'⟩ := mem_inter.mp hu₀
      obtain ⟨hv,hv'⟩ := mem_inter.mp hv₀
      rcases mem_insert.mp hu' with hu'' | huC
      · subst x
        rcases mem_insert.mp hv' with heq | hvC
        · exact heq.symm
        exact (hxz (mem_biUnion.mpr ⟨v,hvC,shared_zone hab hv hu⟩)).elim
      rcases mem_insert.mp hv' with hv'' | hvC
      · subst x
        exact (hxz (mem_biUnion.mpr ⟨u,huC,shared_zone hab hu hv⟩)).elim
      exact card_le_one.mp (ht hab) u (mem_inter.mpr ⟨hu,huC⟩) v (mem_inter.mpr ⟨hv,hvC⟩)
    · intro y hy z hz
      have hy' : y ∉ Z := by
        intro h
        obtain ⟨a,ha,hay⟩ := mem_biUnion.mp h
        exact hy (mem_biUnion.mpr ⟨a,mem_insert_of_mem ha,hay⟩)
      rcases mem_insert.mp hz with rfl | h
      · exact hmax y (mem_compl.mpr hy')
      exact hdom y hy' z h


theorem block_gain (hg : Admissible G r) (he : G.edgeFinset.card + 1 = eFunction n r)
    (hd : ∀ x, G.degree x ≤ d) (hu : Protected G U) (k : ℕ)
    (hn : 3*k*(1+d+d*(r*r)) < n)
    (hm : 2 * (U.card + 6*k*(1+d+d*(r*r))) * d * (2*r+1) < G.edgeFinset.card) :
    eFunction n r + k ≤ eFunction n (r+1) := by
  obtain ⟨C,hc,ht,hdom⟩ := choose_clones hg hd (3*k) hn
  let V := U ∪ C.biUnion (zone G)
  have hv : V.card ≤ U.card + 3*k*(1+d+d*(r*r)) := by
    refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    exact (union_bound (fun x _ => zone_bound hg hd x)).trans (by rw [hc])
  have hv' : 2 * (V.card + 3*k*(1+d+d*(r*r))) * d * (2*r+1) < G.edgeFinset.card := by
    refine lt_of_le_of_lt ?_ hm
    have ht' : V.card + 3*k*(1+d+d*(r*r)) ≤ U.card + 6*k*(1+d+d*(r*r)) := by
      linarith only [hv]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht'))
  obtain ⟨D,hvd,hD,hlo,hhi⟩ :=
    pack_blocks hg hd (hu.mono (show U ⊆ V from subset_union_left)) k hv'
  obtain ⟨T,htc,htd⟩ := exists_subset_card_eq (show D.card ≤ C.card by omega)
  have hf : ∀ x ∈ D, x ∉ C.biUnion (zone G) := fun _ hx hz =>
    Finset.disjoint_left.mp hvd (mem_union_right _ hz) hx
  have hdt : Disjoint D T := Finset.disjoint_left.mpr fun _ hx hy =>
    hf _ hx (zone_subset G C (htc hy))
  have htt : Thin G T := fun _ _ hab => (card_le_card
    (inter_subset_inter (Subset.refl _) htc)).trans (ht hab)
  exact trade_of_dominance hg he hdt hD.1 htt htd.symm
    (fun x hx y hy h => hf x hx (mem_biUnion.mpr ⟨y,htc hy,adj_zone h.symm⟩))
    (fun x hx y hy => hdom x (hf x hx) y (htc hy)) hlo hD.2

theorem one_clone (hg : Admissible G r) (he : G.edgeFinset.card + 1 = eFunction n r)
    (hu : Protected G U) (hx : x ∉ U) (y : Fin n) (k : ℕ)
    (hk : G.degree x + k + 1 ≤ G.degree y) :
    eFunction n r + k ≤ eFunction n (r+1) := by
  have hne : x ≠ y := by intro h; subst y; omega
  have hs : Survives G {x} := by
    intro a b hab _ _
    by_contra! h
    have := page_two hg hu (show Disjoint U {x} by simp [hx]) hab
      (show pages G a b ⊆ {x} from fun _ hz => h _ hz)
    have := card_le_card (show pages G a b ⊆ {x} from fun _ hz => h _ hz)
    simp only [card_singleton] at *
    omega
  have ht : Thin G {y} := fun _ _ _ =>
    (card_le_card inter_subset_right).trans (le_of_eq (card_singleton _))
  apply trade_gain hg he (by simp [hne]) hs ht (by simp)
  rw [mass_degree,mass_degree]
  simp only [mass,sum_singleton,entry]
  split_ifs <;> omega


theorem degree_control (hg : Admissible G r) (he : G.edgeFinset.card + 1 = eFunction n r)
    (hu : Protected G U) (k : ℕ) (hgap : eFunction n (r+1) < eFunction n r + k)
    (hU : 2*U.card ≤ n) (y : Fin n) : n * G.degree y ≤ 4*G.edgeFinset.card + n*k := by
  have ha (x) (hx : x ∈ Uᶜ) : G.degree y - k ≤ G.degree x := by
    have := mt (one_clone hg he hu (mem_compl.mp hx) y k) (not_le.mpr hgap)
    omega
  have hs : ∑ _x ∈ Uᶜ, (G.degree y - k) ≤ 2*G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    exact (sum_le_sum ha).trans (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  rw [sum_const,smul_eq_mul,card_compl,Fintype.card_fin] at hs
  have h := Nat.mul_le_mul_right (G.degree y - k)
    (show n ≤ 2*(n-U.card) by omega)
  rw [mul_assoc, Nat.mul_sub] at h
  omega

/-- Add all missing edges inside S. -/
def fill (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj a b := G.Adj a b ∨ (a ∈ S ∧ b ∈ S ∧ a ≠ b)
  symm := by
    constructor
    intro a b h
    exact h.elim (fun h => .inl h.symm) fun h => .inr ⟨h.2.1,h.1,h.2.2.symm⟩
  loopless := by constructor; intro a h; exact h.elim (fun h => h.ne rfl) (fun h => h.2.2 rfl)

theorem fill_adj {a b} {S : Finset (Fin n)} :
    (fill G S).Adj a b ↔ G.Adj a b ∨ (a ∈ S ∧ b ∈ S ∧ a ≠ b) := Iff.rfl


def Separated (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ G.Adj a b ∧ ∀ z, G.Adj a z → ¬ G.Adj b z

theorem admissible_fill (hg : Admissible G r) (hr : 2 ≤ r) {S : Finset (Fin n)}
    (hc : S.card = 3) (hi : Separated G S) :
    Admissible (fill G S) r := by
  intro a b hab
  rcases fill_adj.mp hab with h | ⟨ha,hb,hne⟩
  · have hp : pages (fill G S) a b = pages G a b := by
      ext z
      simp only [mem_pages,fill_adj]
      constructor
      · rintro ⟨ha|⟨ha,hz,haz⟩,hb|⟨hb,hz',hbz⟩⟩
        · exact ⟨ha,hb⟩
        · exact ((hi b hb z hz' hbz).2 a h.symm ha.symm).elim
        · exact ((hi a ha z hz haz).2 b h hb.symm).elim
        · exact ((hi a ha b hb h.ne).1 h).elim
      · exact fun hz => ⟨Or.inl hz.1,Or.inl hz.2⟩
    rw [hp]
    exact hg h
  · have hp : pages (fill G S) a b = S \ {a,b} := by
      ext z
      have hh := (hi a ha b hb hne).2 z
      have h₁ : z ∈ S → ¬ G.Adj a z := fun hz h => (hi a ha z hz h.ne).1 h
      have h₂ : z ∈ S → ¬ G.Adj b z := fun hz h => (hi b hb z hz h.ne).1 h
      simp only [mem_pages,fill_adj,mem_sdiff,mem_insert,mem_singleton]
      grind
    have hcard := card_sdiff_add_card_eq_card
      (show ({a,b} : Finset (Fin n)) ⊆ S by simp [subset_iff,ha,hb])
    rw [hp, ← card_pos]
    simp [hc,hne] at hcard
    omega

noncomputable def ballTwo (G : SimpleGraph (Fin n)) (a : Fin n) : Finset (Fin n) :=
  insert a (G.neighborFinset a ∪ (G.neighborFinset a).biUnion fun b => G.neighborFinset b)

theorem ball_bound (hd : ∀ x, G.degree x ≤ d) (a : Fin n) :
    (ballTwo G a).card ≤ 1+d+d*d := by
  have hd' (x) : (G.neighborFinset x).card ≤ d := by
    rw [card_neighborFinset_eq_degree]; exact hd x
  unfold ballTwo
  rw [show 1+d+d*d = d+d*d+1 by omega]
  exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add (hd' a) ((union_bound (fun x _ => hd' x)).trans
      (Nat.mul_le_mul_right _ (hd' a))))) _)

theorem separated_set (hd : ∀ x, G.degree x ≤ d) (k : ℕ)
    (hn : (k-1)*(1+d+d*d) < n) :
    ∃ S, S.card = k ∧ Separated G S := by
  induction k with
  | zero => exact ⟨∅,rfl,by simp [Separated]⟩
  | succ k ih =>
    obtain ⟨S,hs,hi⟩ := ih (lt_of_le_of_lt (by gcongr; omega) hn)
    have hlt : (S.biUnion (ballTwo G)).card < (univ : Finset (Fin n)).card := by
      rw [card_univ,Fintype.card_fin]
      refine lt_of_le_of_lt (union_bound (fun x _ => ball_bound hd x)) ?_
      rwa [hs]
    obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hxx : x ∉ S := fun h => hx (mem_biUnion.mpr ⟨x,h,mem_insert_self ..⟩)
    have hfar (y) (hy : y ∈ S) : ¬ G.Adj y x ∧ ∀ z, G.Adj y z → ¬ G.Adj x z := by
      have h : x ∉ ballTwo G y := fun h => hx (mem_biUnion.mpr ⟨y,hy,h⟩)
      constructor
      · exact fun h' => h (mem_insert_of_mem (mem_union_left _ ((G.mem_neighborFinset _ _).mpr h')))
      · intro z hyz hxz
        exact h (mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
          ⟨z,(G.mem_neighborFinset _ _).mpr hyz,(G.mem_neighborFinset _ _).mpr hxz.symm⟩)))
    refine ⟨insert x S,by rw [card_insert_of_notMem hxx,hs],?_⟩
    intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | ha'
    · rcases mem_insert.mp hb with rfl | hb'
      · exact (hab rfl).elim
      exact ⟨fun h => (hfar b hb').1 h.symm,fun z hz h => (hfar b hb').2 z h hz⟩
    rcases mem_insert.mp hb with rfl | hb'
    · exact hfar a ha'
    exact hi a ha' b hb' hab

theorem order_bound (hg : Admissible G r) (hr : 2 ≤ r)
    (he : G.edgeFinset.card + 1 = eFunction n r) (hd : ∀ x, G.degree x ≤ d) :
    n ≤ 2*(1+d+d*d) := by
  by_contra! h
  obtain ⟨S,h3,hi⟩ := separated_set hd 3 h
  have hlt := (admissible_fill hg hr h3 hi).lt_threshold
  have hinc : G.edgeFinset ⊂ (fill G S).edgeFinset := by
    constructor
    · intro e
      induction e using Sym2.ind with
      | h a b => exact fun he => mem_edgeFinset.mpr (fill_adj.mpr (.inl (mem_edgeFinset.mp he)))
    · intro hsub
      obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp (show 1 < S.card by omega)
      exact (hi a ha b hb hne).1 (mem_edgeFinset.mp (hsub (show s(a,b) ∈ (fill G S).edgeFinset from
        mem_edgeFinset.mpr (fill_adj.mpr (.inr ⟨ha,hb,hne⟩)))))
  have := card_lt_card hinc
  omega


/-- If the consecutive gap is small, many vertices must occur as sole witnesses.
The last term becomes negligible relative to n² for fixed r and k. -/
theorem private_bound (hg : Admissible G r) (hr : 2 ≤ r)
    (he : G.edgeFinset.card + 1 = eFunction n r) (hu : Protected G U)
    (k : ℕ) (hn : 2*(1+2*k+(2*k)*(2*k)) < n)
    (hgap : eFunction n (r+1) < eFunction n r + k) :
    n*n ≤ 16*(2*r+1) * (U.card*n + 6*k*(n + 8*G.edgeFinset.card*(1+r*r))) := by
  by_cases hU : 2*U.card ≤ n
  case neg =>
    have h := Nat.mul_le_mul_right n (show n ≤ 2*U.card by omega)
    nlinarith only [h, Nat.zero_le (r*U.card*n),
      Nat.zero_le (16*(2*r+1)*(6*k*(n + 8*G.edgeFinset.card*(1+r*r)))),
      Nat.zero_le (U.card*n)]
  have hn' : 0 < n := by omega
  obtain ⟨y,_,hy⟩ := exists_max_image univ (fun x => G.degree x)
    (show (univ : Finset (Fin n)).Nonempty by simpa [← card_pos] using hn')
  let d := G.degree y
  have hd : ∀ x, G.degree x ≤ d := fun x => hy x (mem_univ _)
  have hlo : 2*k < d := by
    by_contra! h
    exact hn.not_ge (order_bound hg hr he (fun x => (hd x).trans h))
  have hpos : 0 < d := by omega
  have hdm : n*d ≤ 8*G.edgeFinset.card := by
    have hc : n*d ≤ 4*G.edgeFinset.card + n*k := degree_control hg he hu k hgap hU y
    have h := Nat.mul_le_mul_left n hlo.le
    rw [show n*(2*k) = 2*(n*k) by ring] at h
    omega
  let Z := 1+d+d*(r*r)
  have hs : n ≤ 16*(2*r+1)*(U.card + 6*k*Z) := by
    by_cases hsmall : 3*k*Z < n
    · have hcharge : G.edgeFinset.card ≤ 2*(U.card+6*k*Z)*d*(2*r+1) :=
        le_of_not_gt fun h => hgap.not_ge (block_gain hg he hd hu k hsmall h)
      apply Nat.le_of_mul_le_mul_right _ hpos
      exact hdm.trans ((Nat.mul_le_mul_left 8 hcharge).trans (by ring_nf; exact le_rfl))
    have h : n ≤ U.card + 6*k*Z := by
      have hh : 6*k*Z = 2*(3*k*Z) := by ring
      omega
    exact h.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hz : Z*n ≤ n + 8*G.edgeFinset.card*(1+r*r) := by
    rw [show Z*n = n + n*d*(1+r*r) by dsimp [Z]; ring]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hdm) _
  calc
    n*n ≤ (16*(2*r+1)*(U.card + 6*k*Z))*n := Nat.mul_le_mul_right _ hs
    _ = 16*(2*r+1)*(U.card*n + 6*k*(Z*n)) := by ring
    _ ≤ _ := by gcongr

end Erdos600.Structural

/-! ## The obstruction at bounded gap, uniformly in the choice of extremizer -/

open Finset SimpleGraph Filter
open scoped Classical Topology

namespace Erdos600.Structural

variable {n r : ℕ} {G : SimpleGraph (Fin n)}

theorem small_triangle_count (hg : Admissible G r) :
    (G.cliqueFinset 3).card ≤ n*n*r := by
  have he : G.edgeFinset.card ≤ n*n := by
    have h := G.sum_degrees_eq_twice_card_edges
    have hd : ∑ x, G.degree x ≤ ∑ _x : Fin n, n := by
      apply sum_le_sum
      intro x _
      rw [← card_neighborFinset_eq_degree]
      simpa using card_le_univ (G.neighborFinset x)
    simp only [h,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hd
    omega
  let T (e : Sym2 (Fin n)) := (book G e).image fun z => insert z e.toFinset
  have hs : G.cliqueFinset 3 ⊆ G.edgeFinset.biUnion T := by
    intro t ht
    obtain ⟨a,b,c,hab,hac,hbc,heq⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp ht)
    refine mem_biUnion.mpr ⟨s(a,b),mem_edgeFinset.mpr hab,?_⟩
    refine mem_image.mpr ⟨c,mem_pages.mpr ⟨hac,hbc⟩,?_⟩
    ext z
    simp [heq,Sym2.toFinset_mk_eq]
    tauto
  have ht (e) (he : e ∈ G.edgeFinset) : (T e).card ≤ r := by
    refine card_image_le.trans ?_
    induction e using Sym2.ind with
    | h a b => exact (hg (show G.Adj a b from mem_edgeFinset.mp he)).2.le
  exact (card_le_card hs).trans ((union_bound ht).trans (Nat.mul_le_mul_right _ he))

theorem removal_cost (hg : Admissible G r) {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hle : H ≤ G) (ht : H.CliqueFree 3) :
    G.edgeFinset.card ≤ (G.edgeFinset.card - H.edgeFinset.card) * (2*r+1) := by
  have hs : H.edgeFinset ⊆ G.edgeFinset :=
    fun _ h => mem_edgeFinset.mpr (edgeSet_mono hle (mem_edgeFinset.mp h))
  have hd : (G.edgeFinset \ H.edgeFinset).card = G.edgeFinset.card - H.edgeFinset.card :=
    by have := card_sdiff_add_card_eq_card hs; omega
  rw [← hd]
  by_contra! h
  obtain ⟨a,b,c,hab,hac,hbc,h₁,h₂,h₃⟩ := clean_triangle hg _ sdiff_subset h
  have hkeep {a b} (ha : G.Adj a b) (hn : s(a,b) ∉ G.edgeFinset \ H.edgeFinset) :
      H.Adj a b := by
    by_contra hc
    exact hn (mem_sdiff.mpr ⟨mem_edgeFinset.mpr ha,fun hh => hc (mem_edgeFinset.mp hh)⟩)
  exact ht _ (is3Clique_triple_iff.mpr ⟨hkeep hab h₁,hkeep hac h₂,hkeep hbc h₃⟩)

theorem sparse (r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n), Admissible G r →
      (G.edgeFinset.card : ℝ) ≤ c * n ^ 2 := by
  let ε := c / (2*(r : ℝ)+1)
  have he : 0 < ε := by unfold ε; positivity
  have hp := triangleRemovalBound_pos he
  obtain ⟨N,hN⟩ := exists_nat_gt ((r : ℝ) / triangleRemovalBound ε)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn₁
  intro G hg
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn₁
  have hlt : (r : ℝ) < n * triangleRemovalBound ε :=
    (div_lt_iff₀ hp).mp (hN.trans_le (by exact_mod_cast hn))
  have htri : ((G.cliqueFinset 3).card : ℝ) <
      triangleRemovalBound ε * (Fintype.card (Fin n) : ℝ)^3 := by
    rw [Fintype.card_fin]
    calc
      _ ≤ (n : ℝ)*n*r := by exact_mod_cast small_triangle_count hg
      _ < (n : ℝ)*n*(n * triangleRemovalBound ε) :=
        mul_lt_mul_of_pos_left hlt (by positivity)
      _ = _ := by ring
  obtain ⟨H,hle,inst,hcost,hfree⟩ := triangle_removal htri
  let : DecidableRel H.Adj := inst
  have hn' := card_le_card (show H.edgeFinset ⊆ G.edgeFinset from
    fun _ h => mem_edgeFinset.mpr (edgeSet_mono hle (mem_edgeFinset.mp h)))
  have hbound : (G.edgeFinset.card : ℝ) ≤
      ((G.edgeFinset.card-H.edgeFinset.card : ℕ) : ℝ) * (2*r+1 : ℝ) := by
    exact_mod_cast removal_cost hg hle hfree
  rw [Nat.cast_sub hn'] at hbound
  simp only [Fintype.card_fin,Nat.cast_pow] at hcost
  refine hbound.trans ((mul_le_mul_of_nonneg_right hcost.le (by positivity)).trans ?_)
  unfold ε
  field_simp
  exact le_rfl


theorem scale_estimate {n p m A B R : ℕ} (hA : 0 < A) (hR : 0 < R)
    (hn : 0 < n) (hl : 4*A*B ≤ n)
    (hm : (m : ℝ) ≤ (1 / (4*A*(B+1)*R : ℝ)) * (n : ℝ)^2)
    (hb : n*n ≤ A*(p*n+B*(n+R*m))) : n ≤ 2*A*p := by
  have hm' : 4*A*(B+1)*R*m ≤ n*n := by
    have hh : (4*A*(B+1)*R : ℝ)*m ≤ (n : ℝ)*n := by
      have hp : (0 : ℝ) < 4*A*(B+1)*R := by positivity
      rw [one_div, inv_mul_eq_div] at hm
      rw [mul_comm,← sq]
      exact (le_div_iff₀ hp).mp hm
    exact_mod_cast hh
  apply Nat.le_of_mul_le_mul_right _ hn
  linarith only [hm',hb,Nat.mul_le_mul_right n hl,Nat.zero_le (A*R*m)]

/-- On any bounded-gap subsequence a positive fraction of the vertices must
be unique witnesses. The fraction does not depend on the bound for the gap. -/
theorem private_density (r : ℕ) (hr : 2 ≤ r) (k : ℕ) :
    ∀ᶠ n in atTop, eFunction n (r+1) < eFunction n r + k →
      ∀ G : SimpleGraph (Fin n), Admissible G r →
      G.edgeFinset.card + 1 = eFunction n r →
      ∀ U, Protected G U → n ≤ 32*(2*r+1)*U.card := by
  let A := 16*(2*r+1)
  let B := 6*k
  let R := 8*(1+r*r)
  have ha : 0 < A := by unfold A; positivity
  have hr' : 0 < R := by unfold R; positivity
  have hc : (0 : ℝ) < 1 / (4*A*(B+1)*R : ℝ) := by positivity
  filter_upwards [sparse r hc,eventually_ge_atTop (4*A*B),
    eventually_gt_atTop (2*(1+2*k+(2*k)*(2*k)))] with n hs hl hn
  intro hgap G hg he U hu
  have hb := private_bound hg hr he hu k hn hgap
  have hb' : n*n ≤ A*(U.card*n+B*(n+R*G.edgeFinset.card)) := by
    unfold A B R
    convert hb using 1
    ring
  have h := scale_estimate ha hr' (by omega : 0 < n) hl (hs G hg) hb'
  simpa only [A, ← mul_assoc, show (2:ℕ)*16 = 32 from rfl] using h

/-- Sufficient condition for the first limit, at each fixed r. -/
theorem gap_of_few_private (r : ℕ) (hr : 2 ≤ r)
    (h : ∀ᶠ n in atTop, ∃ G : SimpleGraph (Fin n), Admissible G r ∧
      G.edgeFinset.card + 1 = eFunction n r ∧
      ∃ U, Protected G U ∧ 32*(2*r+1)*U.card < n) :
    Tendsto (fun n ↦ (eFunction n (r+1) : ℝ) - (eFunction n r : ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨k,hk⟩ := exists_nat_gt b
  filter_upwards [h, private_density r hr k] with n he hn
  obtain ⟨G,hg,he,U,hu,hsmall⟩ := he
  have hle : eFunction n r + k ≤ eFunction n (r+1) :=
    le_of_not_gt fun h' => hsmall.not_ge (hn h' G hg he U hu)
  refine hk.le.trans (le_sub_iff_add_le.mpr ?_)
  rw [add_comm]
  exact_mod_cast hle

end Erdos600.Structural

/-! ## Spoke deletion, support repair and bounded common neighborhoods -/

open Finset SimpleGraph
open scoped Classical

namespace Erdos600.Structural

variable {n r k : ℕ} {G H : SimpleGraph (Fin n)} {x y z : Fin n} {S Y : Finset (Fin n)}

def supported (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj a b := G.Adj a b ∧ (pages G a b).Nonempty
  symm := by
    constructor
    intro a b h
    exact ⟨h.1.symm, by rw [pages_swap]; exact h.2⟩
  loopless := by constructor; intro a h; exact h.1.ne rfl

theorem supported_le (G : SimpleGraph (Fin n)) : supported G ≤ G :=
  fun _ _ h => h.1

theorem supported_admissible (hg : Admissible G r) (hh : H ≤ G) :
    Admissible (supported H) r := by
  intro a b h
  obtain ⟨z,hz⟩ := h.2
  obtain ⟨ha,hb⟩ := mem_pages.mp hz
  have haz : (supported H).Adj a z :=
    ⟨ha,b,mem_pages.mpr ⟨h.1,hb.symm⟩⟩
  have hbz : (supported H).Adj b z :=
    ⟨hb,a,mem_pages.mpr ⟨h.1.symm,ha.symm⟩⟩
  exact ⟨⟨z,mem_pages.mpr ⟨haz,hbz⟩⟩,
    (card_le_card (pages_mono ((supported_le H).trans hh))).trans_lt (hg (hh h.1)).2⟩

noncomputable def repaired (G : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n))) :=
  supported (G.deleteEdges (F : Set (Sym2 (Fin n))))

theorem repaired_le (G : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n))) :
    repaired G F ≤ G := (supported_le _).trans (deleteEdges_le _)

theorem lost_edge (hg : Admissible G r) (F : Finset (Sym2 (Fin n)))
    (h : G.Adj x y) (hn : ¬ (repaired G F).Adj x y) :
    s(x,y) ∈ F.biUnion (footprint G) := by
  obtain ⟨z,hz⟩ := (hg h).1
  obtain ⟨hx,hy⟩ := mem_pages.mp hz
  by_cases h₁ : s(x,y) ∈ F
  · exact mem_biUnion.mpr ⟨_,h₁,mem_insert_self ..⟩
  by_cases h₂ : s(x,z) ∈ F
  · exact mem_biUnion.mpr ⟨_,h₂,footprint_member h hy.symm⟩
  by_cases h₃ : s(y,z) ∈ F
  · rw [Sym2.eq_swap]
    exact mem_biUnion.mpr ⟨_,h₃,footprint_member h.symm hx.symm⟩
  exact (hn ⟨deleteEdges_adj.mpr ⟨h,h₁⟩,z,mem_pages.mpr
    ⟨deleteEdges_adj.mpr ⟨hx,h₂⟩,deleteEdges_adj.mpr ⟨hy,h₃⟩⟩⟩).elim

theorem exact_repair_cost (hg : Admissible G r)
    (F : Finset (Sym2 (Fin n))) (hf : F ⊆ G.edgeFinset) :
    G.edgeFinset.card ≤ (repaired G F).edgeFinset.card + F.card*(2*r-1) := by
  have hs : G.edgeFinset ⊆ (repaired G F).edgeFinset ∪ F.biUnion (footprint G) := by
    intro e
    induction e using Sym2.ind with
    | h a b =>
      intro he
      by_cases h : (repaired G F).Adj a b
      · exact mem_union_left _ (mem_edgeFinset.mpr h)
      exact mem_union_right _ (lost_edge hg F (mem_edgeFinset.mp he) h)
  refine (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  apply union_bound
  intro e he
  have he' := hf he
  induction e using Sym2.ind with
  | h a b =>
    have h : G.Adj a b := mem_edgeFinset.mp he'
    have hle : (book G s(a,b)).card ≤ r-1 := by
      rw [book_pair]
      have := (hg h).2
      omega
    have hr := (hg h).2
    unfold footprint
    refine (card_insert_le _ _).trans (le_trans (Nat.add_le_add_right
      (union_bound (m := r-1) (fun _ _ => card_image_le.trans hle)) _) ?_)
    rw [Sym2.toFinset_mk_eq,card_pair h.ne]
    omega

noncomputable def cut (x : Fin n) (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  S.image fun a => s(x,a)

noncomputable def rim (G : SimpleGraph (Fin n)) (x : Fin n) (S : Finset (Fin n)) :=
  S ∪ S.biUnion (pages G x)

theorem cut_subset (hs : S ⊆ G.neighborFinset x) : cut x S ⊆ G.edgeFinset := by
  apply image_subset_iff.mpr
  exact fun a ha => mem_edgeFinset.mpr ((G.mem_neighborFinset x a).mp (hs ha))

theorem rim_subset (hs : S ⊆ G.neighborFinset x) : rim G x S ⊆ G.neighborFinset x := by
  apply union_subset hs
  intro z hz
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp hz
  exact (G.mem_neighborFinset x z).mpr (mem_pages.mp ha).1

theorem rim_size (hg : Admissible G r) (hs : S ⊆ G.neighborFinset x) :
    (rim G x S).card ≤ S.card + S.card*r :=
  (card_union_le _ _).trans (Nat.add_le_add_left
    (union_bound fun _ ha => (hg ((G.mem_neighborFinset _ _).mp (hs ha))).2.le) _)

theorem lost_tip (hg : Admissible G r) {a b : Fin n}
    (h : G.Adj a b) (hn : ¬ (repaired G (cut x S)).Adj a b) :
    a = x ∨ a ∈ rim G x S := by
  obtain ⟨e,he,hf⟩ := mem_biUnion.mp (lost_edge hg _ h hn)
  obtain ⟨z,hz,rfl⟩ := mem_image.mp he
  rw [footprint,mem_insert] at hf
  rcases hf with heq | hp
  · rw [Sym2.eq_iff] at heq
    exact heq.elim (fun h => Or.inl h.1) fun h => Or.inr (mem_union_left _ (h.1.symm ▸ hz))
  obtain ⟨u,hu,hw⟩ := mem_biUnion.mp hp
  obtain ⟨w,hw,heq⟩ := mem_image.mp hw
  rw [Sym2.eq_iff] at heq
  rw [Sym2.mem_toFinset,Sym2.mem_iff] at hu
  have hz' : z ∈ rim G x S := mem_union_left _ hz
  have hw' : w ∈ rim G x S := mem_union_right _ (mem_biUnion.mpr ⟨z,hz,hw⟩)
  grind

theorem residual (hg : Admissible G r) (hs : S ⊆ G.neighborFinset x)
    (hy : x ≠ y) (hn : ¬ G.Adj x y) :
    pages G x y \ rim G x S ⊆ pages (repaired G (cut x S)) x y := by
  intro z hz
  obtain ⟨hp,hzr⟩ := mem_sdiff.mp hz
  obtain ⟨hx,hyz⟩ := mem_pages.mp hp
  apply mem_pages.mpr
  constructor
  · by_contra h
    exact hzr ((lost_tip hg hx.symm (fun h' => h h'.symm)).resolve_left hx.ne.symm)
  · by_contra h
    exact hn ((G.mem_neighborFinset _ _).mp (rim_subset hs
      ((lost_tip hg hyz h).resolve_left hy.symm)))

theorem residual_sub (G : SimpleGraph (Fin n)) (x y : Fin n) (S : Finset (Fin n)) :
    pages (repaired G (cut x S)) x y ⊆ pages G x y \ S := by
  intro z hz
  have h := (mem_pages.mp hz).1
  exact mem_sdiff.mpr ⟨pages_mono (repaired_le _ _) hz,
    fun h' => (deleteEdges_adj.mp h.1).2 (mem_image.mpr ⟨z,h',rfl⟩)⟩


theorem Fan.insert_leaf (f : Fan H r x Y) (hl : Light H r x y)
    (hi : ∀ a ∈ Y, ¬ H.Adj y a)
    (hp : ∀ a ∈ Y, ∀ b ∈ pages H x y, b ∉ pages H x a) :
    Fan H r x (insert y Y) := by
  constructor
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha'
    · exact hl
    exact f.light _ ha'
  · intro a ha b hb
    rcases mem_insert.mp ha with h | ha' <;> rcases mem_insert.mp hb with g | hb'
    · exact fun he => he.ne (h.trans g.symm)
    · subst a; exact hi b hb'
    · subst b; exact fun h => hi a ha' h.symm
    exact f.independent _ ha' _ hb'
  · intro t hxt a ha hta b hb htb
    rcases mem_insert.mp ha with h | ha' <;> rcases mem_insert.mp hb with g | hb'
    · exact h.trans g.symm
    · subst a
      exact (hp b hb' t (mem_pages.mpr ⟨hxt,hta.symm⟩) (mem_pages.mpr ⟨hxt,htb.symm⟩)).elim
    · subst b
      exact (hp a ha' t (mem_pages.mpr ⟨hxt,htb.symm⟩) (mem_pages.mpr ⟨hxt,hta.symm⟩)).elim
    exact f.capacity _ hxt _ ha' hta _ hb' htb

theorem fan_cover (hg : Admissible G r) (hle : H ≤ G) (x z : Fin n) :
    ∃ Y T : Finset (Fin n), Fan H r x Y ∧ T ⊆ G.neighborFinset x ∧
      T.card ≤ (Y.card + Y.card*r)*r ∧
      ∀ y, G.Adj z y → Light H r x y → ∃ t ∈ pages H x y, t ∈ T := by
  let L := univ.filter (fun y => G.Adj z y ∧ Light H r x y)
  let A := L.powerset.filter (Fan H r x)
  have he : Fan H r x ∅ := by constructor <;> simp
  obtain ⟨Y,hy,hymax⟩ := exists_max_image A Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), he⟩⟩
  obtain ⟨hyl,hf⟩ := mem_filter.mp hy
  have hyL := mem_powerset.mp hyl
  let B := rim G z Y ∩ L
  let T := B.biUnion (pages H x)
  have hyz : Y ⊆ G.neighborFinset z := by
    intro a ha
    exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp (hyL ha)).2.1
  have ht : T ⊆ G.neighborFinset x := by
    intro b hb
    obtain ⟨a,_,hab⟩ := mem_biUnion.mp hb
    exact (G.mem_neighborFinset _ _).mpr (hle (mem_pages.mp hab).1)
  have hc : T.card ≤ (Y.card + Y.card*r)*r := by
    have hB : B.card ≤ Y.card + Y.card*r :=
      (card_le_card inter_subset_left).trans (rim_size hg hyz)
    exact (union_bound (fun _ ha =>
      (mem_filter.mp (mem_inter.mp ha).2).2.2.2.2.2)).trans (Nat.mul_le_mul_right _ hB)
  refine ⟨Y,T,hf,ht,hc,?_⟩
  intro y hzy hl
  have hL : y ∈ L := mem_filter.mpr ⟨mem_univ _,hzy,hl⟩
  have hyB : Y ⊆ B := fun a ha => mem_inter.mpr ⟨mem_union_left _ ha,hyL ha⟩
  by_contra! h
  have hny : y ∉ B := by
    intro hB
    obtain ⟨t,ht⟩ := hl.2.2.1
    exact h t ht (mem_biUnion.mpr ⟨y,hB,ht⟩)
  have hi : ∀ a ∈ Y, ¬ H.Adj y a := by
    intro a ha hya
    exact hny (mem_inter.mpr ⟨mem_union_right _ (mem_biUnion.mpr
      ⟨a,ha,mem_pages.mpr ⟨hzy,hle hya.symm⟩⟩),hL⟩)
  have hp : ∀ a ∈ Y, ∀ t ∈ pages H x y, t ∉ pages H x a :=
    fun a ha t ht hat => h t ht (mem_biUnion.mpr ⟨a,hyB ha,hat⟩)
  have h' := hymax (insert y Y) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hL hyL),hf.insert_leaf hl hi hp⟩)
  rw [card_insert_of_notMem (fun hy => hny (hyB hy))] at h'
  omega


def stepSize (r k s : ℕ) : ℕ :=
  let b := k + s*(2*r-1)
  s + s*r + (b + b*r)*r

theorem step_bound (hg : Admissible G r) (he : G.edgeFinset.card + 1 = eFunction n r)
    (hgap : eFunction n (r+1) < eFunction n r + k) (hs : S ⊆ G.neighborFinset x)
    (z : Fin n) (s : ℕ) (hsize : S.card ≤ s) :
    ∃ V, S ⊆ V ∧ V ⊆ G.neighborFinset x ∧ V.card ≤ stepSize r k s ∧
      ∀ y, G.Adj z y → x ≠ y → ¬ G.Adj x y →
        (pages G x y \ S).card ≤ r → (pages G x y \ S).Nonempty →
        ∃ t ∈ pages G x y \ S, t ∈ V := by
  let H := repaired G (cut x S)
  have hh : Admissible H r := supported_admissible hg (deleteEdges_le _)
  obtain ⟨Y,T,hf,ht,htc,hcover⟩ := fan_cover hg (show H ≤ G from repaired_le ..) x z
  have hcost : G.edgeFinset.card ≤ H.edgeFinset.card + s*(2*r-1) :=
    (exact_repair_cost hg _ (cut_subset hs)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_image_le.trans hsize)) _)
  have hgain := hf.gain hh
  have hy : Y.card ≤ k + s*(2*r-1) := by omega
  have hv : (rim G x S ∪ T).card ≤ stepSize r k s := by
    refine (card_union_le _ _).trans (Nat.add_le_add (rim_size hg hs) htc |>.trans ?_)
    unfold stepSize
    dsimp only
    gcongr
  refine ⟨rim G x S ∪ T, subset_union_left.trans subset_union_left,
    union_subset (rim_subset hs) ht, hv, ?_⟩
  intro y hzy hne hn hcard hnon
  obtain ⟨a,ha⟩ := hnon
  have hsub : pages H x y ⊆ pages G x y \ S := residual_sub G x y S
  by_cases h : a ∈ rim G x S
  · exact ⟨a,ha,mem_union_left _ h⟩
  have hp : a ∈ pages H x y := residual hg hs hne hn
    (mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,h⟩)
  have hl : Light H r x y := ⟨hne, fun h => hn (repaired_le _ _ h),
    ⟨a,hp⟩,(card_le_card hsub).trans hcard⟩
  obtain ⟨b,hb,hb'⟩ := hcover y hzy hl
  exact ⟨b,hsub hb,mem_union_right _ hb'⟩

def closureSize (r k : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => stepSize r k (closureSize r k i)

theorem reduce_petals (hg : Admissible G r) (he : G.edgeFinset.card + 1 = eFunction n r)
    (hgap : eFunction n (r+1) < eFunction n r + k) (hxz : G.Adj x z) (i : ℕ) :
    ∃ S, S ⊆ G.neighborFinset x ∧ S.card ≤ closureSize r k i ∧
      ∀ y, G.Adj z y → x ≠ y → ¬ G.Adj x y → (pages G x y).card ≤ r+1 →
        (pages G x y \ S).card ≤ r-i := by
  induction i with
  | zero =>
    refine ⟨{z},singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr hxz),
      by simp [closureSize],?_⟩
    intro y hzy _ _ hc
    have := card_sdiff_add_card_eq_card
      (singleton_subset_iff.mpr (show z ∈ pages G x y from mem_pages.mpr ⟨hxz,hzy.symm⟩))
    rw [card_singleton] at this
    omega
  | succ i ih =>
    obtain ⟨S,hs,hc,hp⟩ := ih
    obtain ⟨V,hsv,hv,hbound,hh⟩ := step_bound hg he hgap hs z _ hc
    refine ⟨V,hv,hbound,?_⟩
    intro y hzy hne hn hc
    have ha := hp y hzy hne hn hc
    have hsub : pages G x y \ V ⊆ pages G x y \ S := sdiff_subset_sdiff (Subset.refl _) hsv
    by_cases h : (pages G x y \ S).Nonempty
    · obtain ⟨a,ha',hav⟩ := hh y hzy hne hn (ha.trans (Nat.sub_le ..)) h
      have ht := card_lt_card (show pages G x y \ V ⊂ pages G x y \ S from
        ⟨hsub,fun hback => (mem_sdiff.mp (hback ha')).2 hav⟩)
      omega
    rw [← card_pos] at h
    have := card_le_card hsub
    omega

noncomputable def localTips (G : SimpleGraph (Fin n)) (r : ℕ) (x z : Fin n) : Finset (Fin n) :=
  (univ.filter fun y => G.Adj z y ∧ x ≠ y ∧ ¬ G.Adj x y ∧ (pages G x y).card ≤ r+1).biUnion
    (pages G x)

theorem local_tips_bound (hg : Admissible G r) (he : G.edgeFinset.card + 1 = eFunction n r)
    (hgap : eFunction n (r+1) < eFunction n r + k) (hxz : G.Adj x z) :
    (localTips G r x z).card ≤ closureSize r k r := by
  obtain ⟨S,_,hc,hp⟩ := reduce_petals hg he hgap hxz r
  refine le_trans (card_le_card ?_) hc
  intro a ha
  obtain ⟨y,hy,hya⟩ := mem_biUnion.mp ha
  obtain ⟨_,hzy,hne,hn,hl⟩ := mem_filter.mp hy
  by_contra h
  have := hp y hzy hne hn hl
  have := card_pos.mpr (show (pages G x y \ S).Nonempty from ⟨a,mem_sdiff.mpr ⟨hya,h⟩⟩)
  omega

end Erdos600.Structural

namespace Erdos600.Structural

open Filter

variable {n r k : ℕ} {G : SimpleGraph (Fin n)} {x z : Fin n} {S Y : Finset (Fin n)}

/-- S is a shared set of old spokes to delete. Each new leaf must keep at
least one tip outside the repair region. Distinct leaves may overlap on S. -/
theorem shared_core_gain (hg : Admissible G r)
    (hs : S ⊆ G.neighborFinset x)
    (hy : ∀ a ∈ Y, x ≠ a ∧ ¬ G.Adj x a)
    (hi : ∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b)
    (hl : ∀ a ∈ Y, (pages G x a \ rim G x S).Nonempty ∧ (pages G x a \ S).card ≤ r)
    (hp : ∀ a ∈ Y, ∀ b ∈ Y, ∀ t ∈ pages G x a \ S, t ∈ pages G x b → a = b) :
    G.edgeFinset.card + Y.card < eFunction n (r+1) + S.card*(2*r-1) := by
  let H := repaired G (cut x S)
  have hh : Admissible H r := supported_admissible hg (deleteEdges_le _)
  have hle : H ≤ G := repaired_le ..
  have hf : Fan H r x Y := by
    constructor
    · intro a ha
      obtain ⟨hne,hn⟩ := hy a ha
      exact ⟨hne,fun h => hn (hle h), (hl a ha).1.mono (residual hg hs hne hn),
        (card_le_card (residual_sub G x a S)).trans (hl a ha).2⟩
    · exact fun a ha b hb h => hi a ha b hb (hle h)
    · intro t hxt a ha hta b hb htb
      exact hp a ha b hb t (residual_sub G x a S (mem_pages.mpr ⟨hxt,hta.symm⟩))
        (mem_pages.mpr ⟨hle hxt,hle htb.symm⟩)
  have hcost : G.edgeFinset.card ≤ H.edgeFinset.card + S.card*(2*r-1) :=
    (exact_repair_cost hg _ (cut_subset hs)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ card_image_le) _)
  have := hf.gain hh
  omega

theorem divergence_of_local_tips (r : ℕ)
    (h : ∀ B : ℕ, ∀ᶠ n in atTop, ∃ G : SimpleGraph (Fin n), Admissible G r ∧
        G.edgeFinset.card + 1 = eFunction n r ∧
        ∃ x z, G.Adj x z ∧ B < (localTips G r x z).card) :
    Tendsto (fun n ↦ (eFunction n (r+1) : ℝ) - (eFunction n r : ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨k,hk⟩ := exists_nat_gt b
  filter_upwards [h (closureSize r k r)] with n he
  obtain ⟨G,hg,he,x,z,hxz,hlarge⟩ := he
  have hle : eFunction n r + k ≤ eFunction n (r+1) :=
    le_of_not_gt fun h' => hlarge.not_ge (local_tips_bound hg he h' hxz)
  refine hk.le.trans (le_sub_iff_add_le.mpr ?_)
  rw [add_comm]
  exact_mod_cast hle

end Erdos600.Structural

/-! ## An obstruction to balanced duplication of a cap-one graph -/

open Finset SimpleGraph
open scoped Classical

namespace Erdos600.Structural

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {D C : Finset (Fin n)}

noncomputable def flag (G : SimpleGraph (Fin n)) (x y z : Fin n) : ℤ :=
  if G.Adj x y ∧ G.Adj x z ∧ G.Adj y z then 1 else 0

noncomputable def triMass (G : SimpleGraph (Fin n)) (A B C : Finset (Fin n)) : ℤ :=
  ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C, flag G x y z

theorem triMass_swap (G : SimpleGraph (Fin n)) (A B C : Finset (Fin n)) :
    triMass G A B C = triMass G B A C := by
  unfold triMass
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  have := G.adj_comm y x
  unfold flag
  grind

theorem triMass_swap_last (G : SimpleGraph (Fin n)) (A B C : Finset (Fin n)) :
    triMass G A B C = triMass G A C B := by
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  have := G.adj_comm z y
  unfold flag
  grind

theorem triMass_split (G : SimpleGraph (Fin n)) (A B C : Finset (Fin n)) :
    triMass G A B C + triMass G Aᶜ B C = triMass G univ B C :=
  sum_add_sum_compl A _

theorem flag_sum (hg : Admissible G 2) (x y : Fin n) :
    ∑ z, flag G x y z = entry G x y := by
  by_cases h : G.Adj x y
  · have hc : (pages G x y).card = 1 := by
      have := card_pos.mpr (hg h).1
      have := (hg h).2
      omega
    unfold pages at hc
    simp only [flag, h, true_and, sum_boole, entry, ↓reduceIte]
    exact_mod_cast hc
  simp [flag,h,entry]

theorem triMass_marginal (hg : Admissible G 2) (A B : Finset (Fin n)) :
    triMass G A B univ = mass G A B := by
  unfold triMass
  simp_rw [flag_sum hg]
  rfl

theorem one_deleted (hg : Admissible G 2) (D : Finset (Fin n)) :
    triMass G Dᶜ Dᶜ D = mass G D univ - 2*mass G D D + triMass G D D D := by
  have ha := triMass_split G D D D
  rw [triMass_swap G univ,triMass_swap_last G D univ,triMass_marginal hg,
    triMass_swap G Dᶜ D D,triMass_swap_last G D Dᶜ D] at ha
  have hb := triMass_split G D Dᶜ D
  rw [triMass_swap G univ,triMass_swap_last G Dᶜ univ,triMass_marginal hg,
    triMass_swap_last G D Dᶜ D] at hb
  have hc : mass G D D + mass G Dᶜ D = mass G univ D := sum_add_sum_compl D _
  rw [mass_swap G univ D] at hc
  omega

theorem lost_mass (hg : Admissible G 2) (hd : Disjoint D C) (e : D ≃ C)
    (hh : H ≤ G.comap (redirect e)) {r : ℕ} (ha : Admissible H r) :
    mass H univ univ + triMass G Dᶜ Dᶜ D ≤ mass (G.comap (redirect e)) univ univ := by
  let K := G.comap (redirect e)
  let diff := fun a b => entry K a b - entry H a b
  have hn (a b) : 0 ≤ diff a b := by
    have h : H.Adj a b → K.Adj a b := fun he => hh he
    unfold diff entry
    split_ifs <;> first | decide | grind
  have hsub : triMass G Dᶜ Dᶜ D ≤ ∑ a, ∑ b, diff a b := by
    refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := Dᶜ)
      (fun a => sum_nonneg (fun b _ => hn a b)))
    apply sum_le_sum
    intro a ha'
    refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := Dᶜ) (hn a))
    apply sum_le_sum
    intro b hb'
    have hxa : redirect e a = a := by simp [redirect, mem_compl.mp ha']
    have hxb : redirect e b = b := by simp [redirect, mem_compl.mp hb']
    have hK : entry K a b = entry G a b := by simp [K, entry, comap_adj, hxa, hxb]
    by_cases hab : H.Adj a b
    · obtain ⟨z,hz⟩ := (ha hab).1
      obtain ⟨haz,hbz⟩ := mem_pages.mp hz
      have hxy : G.Adj a b := by simpa [comap_adj,hxa,hxb] using hh hab
      have hz' : redirect e z ∈ pages G a b := mem_pages.mpr
        ⟨by simpa [comap_adj,hxa] using hh haz, by simpa [comap_adj,hxb] using hh hbz⟩
      have hnot : redirect e z ∉ D := by
        unfold redirect
        split
        · exact Finset.disjoint_left.mp hd.symm (Subtype.property _)
        · assumption
      have h0 : ∑ u ∈ D, flag G a b u = 0 := by
        apply sum_eq_zero
        intro u hu
        unfold flag
        split
        · next h =>
          have heq := card_le_one.mp (Nat.le_of_lt_succ (hg hxy).2) _ hz' u
            (mem_pages.mpr h.2)
          exact (hnot (heq.symm ▸ hu)).elim
        · rfl
      rw [h0]
      exact hn a b
    · unfold diff
      rw [hK, show entry H a b = 0 by simp [entry,hab], sub_zero, ← flag_sum hg]
      exact sum_le_univ_sum_of_nonneg (fun u => by unfold flag; split <;> decide)
  unfold diff at hsub
  simp_rw [sum_sub_distrib] at hsub
  change triMass G Dᶜ Dᶜ D ≤ mass (G.comap (redirect e)) univ univ - mass H univ univ at hsub
  omega


/-- The discrepancy assumptions can be checked on the original graph.
The expression on the right in hodd counts each triangle meeting D oddly six times. -/
theorem parity_obstruction (hg : Admissible G 2) (hd : Disjoint D C) (e : D ≃ C)
    (hh : H ≤ G.comap (redirect e)) {r : ℕ} (ha : Admissible H r)
    (L : ℤ)
    (hreg : mass G C univ = mass G D univ)
    (hcut : mass G C C + mass G D D - 2*mass G D C ≤ L)
    (hint : 2*mass G D D ≤ mass G D univ + L)
    (hodd : 5*L < 3*triMass G Dᶜ Dᶜ D + triMass G D D D) :
    H.edgeFinset.card < G.edgeFinset.card := by
  have h₁ := one_deleted hg D
  have h₂ := lost_mass hg hd e hh ha
  have h₃ := redirect_mass G e
  rw [mass_edges,mass_edges] at h₃
  rw [mass_edges,mass_edges] at h₂
  omega

end Erdos600.Structural

/-! ## Packing obstruction to a failure of the ratio limit -/

open Finset SimpleGraph Filter
open scoped Classical Topology

namespace Erdos600.Structural

variable {n r : ℕ} {G : SimpleGraph (Fin n)}

def FullPacking (G : SimpleGraph (Fin n)) (r : ℕ) (P : Finset (Sym2 (Fin n))) : Prop :=
  (∀ e ∈ P, e ∈ G.edgeFinset ∧ (book G e).card = r) ∧
  ∀ e ∈ P, ∀ f ∈ P, e ≠ f → Disjoint (footprint G e) (footprint G f)

theorem footprint_subset {e : Sym2 (Fin n)} (h : e ∈ G.edgeFinset) :
    footprint G e ⊆ G.edgeFinset := by
  induction e using Sym2.ind with
  | h a b =>
    intro f hf
    rcases mem_insert.mp hf with rfl | hf'
    · exact h
    obtain ⟨x,hx,hx'⟩ := mem_biUnion.mp hf'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
    rw [Sym2.mem_toFinset,Sym2.mem_iff] at hx
    obtain ⟨ha,hb⟩ := mem_pages.mp hy
    apply mem_edgeFinset.mpr
    rcases hx with rfl | rfl
    · exact ha
    exact hb

theorem maximal_full_packing (G : SimpleGraph (Fin n)) (r : ℕ) :
    ∃ P, FullPacking G r P ∧ ∀ e ∈ G.edgeFinset, (book G e).card = r →
      ¬ Disjoint (footprint G e) (P.biUnion (footprint G)) := by
  let A := univ.filter (FullPacking G r)
  have he : FullPacking G r ∅ := by simp [FullPacking]
  obtain ⟨P,hP,hmax⟩ := exists_max_image A Finset.card ⟨∅,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have hp := (mem_filter.mp hP).2
  refine ⟨P,hp,?_⟩
  intro e he hb hd
  have hn : e ∉ P := fun h =>
    Finset.disjoint_left.mp hd (mem_insert_self ..) (mem_biUnion.mpr ⟨e,h,mem_insert_self ..⟩)
  have hd' (a) (ha : a ∈ P) : Disjoint (footprint G e) (footprint G a) :=
    Disjoint.mono_right (fun x hx => mem_biUnion.mpr ⟨a,ha,hx⟩) hd
  have hf : FullPacking G r (insert e P) := by
    constructor
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha'
      · exact ⟨he,hb⟩
      exact hp.1 a ha'
    · intro a ha b hb' hne
      rcases mem_insert.mp ha with heq | ha' <;> rcases mem_insert.mp hb' with heq' | hb''
      · exact (hne (heq.trans heq'.symm)).elim
      · subst a; exact hd' b hb''
      · subst b; exact (hd' a ha').symm
      exact hp.2 a ha' b hb'' hne
  have := hmax _ (mem_filter.mpr ⟨mem_univ _,hf⟩)
  rw [card_insert_of_notMem hn] at this
  omega

theorem repaired_lower_cap (hg : Admissible G (r+1)) (F : Finset (Sym2 (Fin n)))
    (hit : ∀ e ∈ G.edgeFinset, (book G e).card = r → ¬ Disjoint (footprint G e) F) :
    Admissible (repaired G F) r := by
  intro a b hab
  have he := repaired_le G F hab
  have hs : Admissible (repaired G F) (r+1) := supported_admissible hg (deleteEdges_le _)
  refine ⟨(hs hab).1,?_⟩
  have hp : pages (repaired G F) a b ⊆ pages G a b := pages_mono (repaired_le ..)
  by_contra! h
  have hc := (hg he).2
  have hh := card_le_card hp
  have heq := eq_of_subset_of_card_le hp (by omega)
  apply hit s(a,b) (mem_edgeFinset.mpr he) (by rw [book_pair]; omega)
  apply Finset.disjoint_left.mpr
  intro f hf
  rcases mem_insert.mp hf with rfl | hf'
  · exact (deleteEdges_adj.mp hab.1).2
  obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hf'
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  rw [book_pair,← heq] at hz
  obtain ⟨ha,hb⟩ := mem_pages.mp hz
  rw [Sym2.mem_toFinset,Sym2.mem_iff] at hx
  rcases hx with rfl | rfl
  · exact (deleteEdges_adj.mp ha.1).2
  exact (deleteEdges_adj.mp hb.1).2

theorem packing_upper (hg : Admissible G (r+1))
    (he : G.edgeFinset.card + 1 = eFunction n (r+1)) :
    ∃ P, FullPacking G r P ∧ eFunction n (r+1) ≤ eFunction n r + P.card*(2*r+1)^2 := by
  obtain ⟨P,hp,hit⟩ := maximal_full_packing G r
  let F := P.biUnion (footprint G)
  have hf : F ⊆ G.edgeFinset := by
    intro e hn
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp hn
    exact footprint_subset (hp.1 _ ha).1 he
  have hc : F.card ≤ P.card*(2*r+1) := by
    apply union_bound
    intro e he
    unfold footprint
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    refine le_trans (union_bound (m := r) (fun _ _ =>
      card_image_le.trans (hp.1 e he).2.le)) (Nat.mul_le_mul_right _ ?_)
    induction e using Sym2.ind with
    | h a b =>
      have h : G.Adj a b := mem_edgeFinset.mp (hp.1 _ he).1
      simp [Sym2.toFinset_mk_eq,h.ne]
  have h₁ := (repaired_lower_cap hg F hit).lt_threshold
  have h₂ := exact_repair_cost hg F hf
  rw [show 2*(r+1)-1=2*r+1 by omega] at h₂
  have h₃ := Nat.mul_le_mul_right (2*r+1) hc
  refine ⟨P,hp,?_⟩
  rw [sq,← mul_assoc]
  omega


theorem ratio_of_small_packing (r : ℕ)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∃ G : SimpleGraph (Fin n),
      Admissible G (r+1) ∧ G.edgeFinset.card + 1 = eFunction n (r+1) ∧
        ∀ P, FullPacking G r P → (P.card : ℝ) < δ * eFunction n r) :
    Tendsto (fun n ↦ (eFunction n (r+1) : ℝ) / eFunction n r) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c : ℝ := ↑((2*r+1)^2 : ℕ)
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [h (ε/c) (div_pos hε hc)] with n hn
  obtain ⟨G,hg,he,hpack⟩ := hn
  obtain ⟨P,hP,hbd⟩ := packing_upper hg he
  have hp : (0 : ℝ) < eFunction n r := by exact_mod_cast threshold_pos n r
  have hge : (eFunction n r : ℝ) ≤ eFunction n (r+1) := by
    exact_mod_cast (threshold_mono (n := n) (Nat.le_succ r))
  have hm : 1 ≤ (eFunction n (r+1) : ℝ) / eFunction n r :=
    (le_div_iff₀ hp).mpr (by simpa using hge)
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hm),sub_lt_iff_lt_add,div_lt_iff₀ hp]
  have hu : (eFunction n (r+1) : ℝ) ≤ eFunction n r + (P.card : ℝ) * c := by
    unfold c; exact_mod_cast hbd
  refine lt_of_le_of_lt hu (lt_of_lt_of_eq
    (add_lt_add_right (mul_lt_mul_of_pos_right (hpack P hP) hc) _) ?_)
  field_simp
  <;> ring

end Erdos600.Structural

/-! ## Consecutive orders and cumulative gaps -/

open Finset SimpleGraph Filter
open scoped Classical Topology

namespace Erdos600.Structural

variable {n r : ℕ} {G : SimpleGraph (Fin n)}

noncomputable def copyAt (x : Fin n) : Fin (n+1) → Fin n := Fin.cases x id

noncomputable def inflate (G : SimpleGraph (Fin n)) (x : Fin n) := G.comap (copyAt x)

theorem copyAt_sum (x : Fin n) (f : Fin n → ℤ) :
    ∑ y, f (copyAt x y) = f x + ∑ y, f y := by
  simp [Fin.sum_univ_succ,copyAt]

theorem copyAt_admissible (hg : Admissible G r) (x : Fin n) :
    Admissible (inflate G x) (r+1) := by
  intro a b hab
  let S := pages G (copyAt x a) (copyAt x b)
  have he : pages (inflate G x) a b =
      univ.filter (fun z => copyAt x z ∈ S) := by
    ext z
    simp [inflate,comap_adj,S]
  have hc := copyAt_sum x (fun y => if y ∈ S then 1 else 0)
  simp only [sum_boole,filter_mem_eq_inter,univ_inter] at hc
  rw [he,← card_pos]
  obtain ⟨hl,hu⟩ := hg (show G.Adj (copyAt x a) (copyAt x b) from hab)
  have h₁ : 0 < S.card := card_pos.mpr hl
  have h₂ : S.card < r := hu
  split at hc <;> omega

theorem copyAt_card (G : SimpleGraph (Fin n)) (x : Fin n) :
    (inflate G x).edgeFinset.card = G.edgeFinset.card + G.degree x := by
  have hs : mass (inflate G x) univ univ =
      mass G univ univ + mass G {x} univ + mass G univ {x} := by
    have hrow (y : Fin (n+1)) :
        ∑ z, entry (inflate G x) y z =
          entry G (copyAt x y) x + ∑ z, entry G (copyAt x y) z :=
      copyAt_sum x (entry G (copyAt x y))
    unfold mass
    simp_rw [hrow, sum_add_distrib]
    rw [copyAt_sum x (fun y => entry G y x),copyAt_sum x (fun y => ∑ z, entry G y z)]
    simp only [sum_singleton,show entry G x x = 0 by simp [entry]]
    ring
  rw [mass_edges,mass_edges,mass_swap G univ {x},mass_degree G {x},sum_singleton] at hs
  omega

theorem next_order (hg : Admissible G r) (he : G.edgeFinset.card + 1 = eFunction n r)
    (x : Fin n) : eFunction n r + G.degree x ≤ eFunction (n+1) (r+1) := by
  have h := (copyAt_admissible hg x).lt_threshold
  rw [copyAt_card] at h
  omega

theorem growth (n r : ℕ) :
    (n+2)*(eFunction n r-1) ≤ n*(eFunction (n+1) (r+1)-1) := by
  obtain ⟨G,hg,he⟩ := extremizer n r
  have hc := sum_le_sum (s := (univ : Finset (Fin n))) (fun x _ => next_order hg he x)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,sum_const,sum_const,
    card_univ,Fintype.card_fin,smul_eq_mul,smul_eq_mul,he.symm] at hc
  have hp := threshold_pos (n+1) (r+1)
  rw [he.symm,Nat.add_sub_cancel,Nat.mul_sub,Nat.mul_one]
  rw [mul_add,mul_one] at hc
  rw [add_mul]
  omega

noncomputable def count (n r : ℕ) : ℝ := ((eFunction n r - 1 : ℕ) : ℝ)

theorem count_eq (n r : ℕ) : count n r = (eFunction n r : ℝ) - 1 := by
  simp only [count,Nat.cast_sub (threshold_pos n r),Nat.cast_one]

theorem count_pos (hr : 2 ≤ r) (hn : 3 ≤ n) : 0 < count n r := by
  obtain ⟨G,hg,he⟩ := extremizer n r
  have hn' : 0 < G.edgeFinset.card := by
    by_contra! h
    have hd : ∀ x, G.degree x ≤ 0 := by
      intro x
      have hh := single_le_sum (f := fun x => G.degree x) (s := univ) (fun _ _ => Nat.zero_le _) (mem_univ x)
      rw [G.sum_degrees_eq_twice_card_edges] at hh
      omega
    have := order_bound hg hr he hd
    omega
  unfold count
  rw [← he,Nat.add_sub_cancel]
  exact_mod_cast hn'

theorem count_mono (n r : ℕ) : count n r ≤ count n (r+1) := by
  simp only [count_eq,sub_le_sub_iff_right]
  exact_mod_cast threshold_mono (Nat.le_succ r)

noncomputable def dens (n r : ℕ) := count n r / ((n : ℝ) * (n+1))

theorem dens_small (r : ℕ) {c : ℝ} (hc : 0 < c) : ∀ᶠ n in atTop, dens n r < c := by
  filter_upwards [sparse r hc,eventually_ge_atTop 1] with n h hn
  obtain ⟨G,hg,he⟩ := extremizer n r
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold dens count
  rw [← he,Nat.add_sub_cancel,div_lt_iff₀ (by positivity)]
  exact (h G hg).trans_lt (by nlinarith [mul_pos hc hn'])

theorem dens_pos (hr : 2 ≤ r) (hn : 3 ≤ n) : 0 < dens n r :=
  div_pos (count_pos hr hn) (by have : 0 < n := (by omega); positivity)

theorem dens_step (r : ℕ) (hn : 0 < n) :
    dens n r ≤ dens (n+1) (r+1) := by
  have h : ((n : ℝ)+2)*count n r ≤ n*count (n+1) (r+1) := by
    unfold count; exact_mod_cast growth n r
  simp only [dens,Nat.cast_add,Nat.cast_one]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (n : ℝ)+1)]

noncomputable def relGap (n r : ℕ) := (count n (r+1) - count n r) / count n (r+1)

theorem relGap_nonneg (n r : ℕ) : 0 ≤ relGap n r :=
  div_nonneg (sub_nonneg.mpr (count_mono n r)) (by unfold count; positivity)

theorem relative_growth (hr : 2 ≤ r) (hn : 3 ≤ n) :
    dens n r * (1-relGap (n+1) r) ≤ dens (n+1) r := by
  have hp := count_pos hr (show 3 ≤ n+1 by omega)
  have hq := count_pos (show 2 ≤ r+1 by omega) (show 3 ≤ n+1 by omega)
  have he : 1-relGap (n+1) r = count (n+1) r / count (n+1) (r+1) := by
    unfold relGap; field_simp; ring
  rw [he]
  refine (mul_le_mul_of_nonneg_right (dens_step r (show 0 < n by omega)) (div_pos hp hq).le).trans_eq ?_
  unfold dens
  field_simp

theorem cumulative (hr : 2 ≤ r) (hn : 3 ≤ n) {m : ℕ} (hm : n ≤ m) :
    dens n r * (1 - ((∑ i ∈ range (m+1), relGap i r) - ∑ i ∈ range (n+1), relGap i r)) ≤
      dens m r := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hpos := count_pos hr (show 3 ≤ m+1 by omega)
    have hpos' := count_pos (show 2 ≤ r+1 by omega) (show 3 ≤ m+1 by omega)
    have hle : 0 ≤ 1 - relGap (m+1) r :=
      sub_nonneg.mpr ((div_le_iff₀ hpos').mpr (by linarith))
    have hsum : (∑ i ∈ range (n+1), relGap i r) ≤ ∑ i ∈ range (m+1), relGap i r :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => relGap_nonneg i r)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right ih hle).trans
      (relative_growth hr (hn.trans hm)))
    rw [sum_range_succ _ (m+1)]
    nlinarith only [mul_nonneg (mul_nonneg (dens_pos hr hn).le (sub_nonneg.mpr hsum))
      (relGap_nonneg (m+1) r)]

theorem nonsummable_relative (hr : 2 ≤ r) : ¬ Summable (fun n => relGap n r) := by
  intro h
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp h.hasSum.tendsto_sum_nat) (1/4) (by norm_num))
  let m := N+3
  have hm : 3 ≤ m := by omega
  have hd := dens_pos hr hm
  obtain ⟨j,hj,hj'⟩ := ((eventually_ge_atTop m).and (dens_small r (half_pos hd))).exists
  have hs := hN (m+1) (by omega)
  have ht := hN (j+1) (by omega)
  simp only [Real.dist_eq,abs_lt] at hs ht
  have hh := cumulative hr hm hj
  apply hj'.not_ge
  refine le_trans ?_ hh
  rw [div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ hd.le
  linarith


/-- Small gaps at all larger orders would force a linear bound already here. -/
theorem linear_of_tail (hn : 0 < n) {k : ℕ}
    (h : ∀ i > n, eFunction i (r+1) ≤ eFunction i r + k) :
    count n r ≤ (k : ℝ) * n := by
  let correction (i : ℕ) := (k : ℝ) / (i+1)
  have step (i : ℕ) (hi : n ≤ i) :
      dens i r - correction i ≤ dens (i+1) r - correction (i+1) := by
    refine le_trans (sub_le_sub (dens_step r (hn.trans_le hi)) (le_refl _)) ?_
    have hb : count (i+1) (r+1) ≤ count (i+1) r + (k : ℝ) := by
      rw [count_eq,count_eq]
      have ht : (eFunction (i+1) (r+1) : ℝ) ≤ eFunction (i+1) r + (k : ℝ) := by
        exact_mod_cast h (i+1) (by omega)
      linarith
    simp only [dens,correction,Nat.cast_succ]
    field_simp
    linarith
  by_contra! hbad
  have hc : 0 < dens n r - correction n := by
    unfold dens correction
    rw [sub_pos,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_lt_mul_of_pos_right hbad (by positivity : 0 < (n : ℝ)+1)]
  obtain ⟨j,hj,hj'⟩ := ((eventually_ge_atTop n).and (dens_small r hc)).exists
  have hi : dens n r - correction n ≤ dens j r - correction j := by
    clear hj'
    induction j,hj using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact ih.trans (step i hi)
  have hp : 0 ≤ correction j := by unfold correction; positivity
  linarith

theorem frequently_large_gap (hr : 2 ≤ r) (k : ℕ) :
    ∃ᶠ n in atTop, eFunction n r + k < eFunction n (r+1) := by
  by_contra h
  simp only [not_frequently,not_lt] at h
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let B := N + 2*(1+3*k+3*k*(3*k)) + 1
  have step (i : ℕ) (hi : B ≤ i) :
      eFunction i r + 2*k + 1 ≤ eFunction (i+1) r := by
    obtain ⟨G,hg,he⟩ := extremizer i r
    have hex : ∃ x, 3*k < G.degree x := by
      by_contra! hd
      have := order_bound hg hr he hd
      unfold B at hi
      omega
    obtain ⟨x,hx⟩ := hex
    have := next_order hg he x
    have := hN (i+1) (by unfold B at hi; omega)
    omega
  have lb (i : ℕ) (hi : B ≤ i) : (i-B)*(2*k+1) < eFunction i r := by
    induction i,hi using Nat.le_induction with
    | base => simpa using threshold_pos B r
    | succ i hi ih =>
      rw [show i+1-B = i-B+1 by omega,add_mul,one_mul]
      exact lt_of_lt_of_le (by omega) (step i hi)
  have hu := linear_of_tail (r := r) (show 0 < 2*B by unfold B; omega) (k := k)
    (fun i hi => hN i (by unfold B at hi; omega))
  unfold count at hu
  have h' : eFunction (2*B) r - 1 ≤ k * (2*B) := by exact_mod_cast hu
  have hl := lb (2*B) (by omega)
  rw [show 2*B-B=B by omega] at hl
  have hb : 0 < B := by unfold B; omega
  have hi : eFunction (2*B) r ≤ k * (2*B)+1 := by omega
  nlinarith

end Erdos600.Structural

/-! ## Lower bound from three-term progression-free sets -/

open Finset SimpleGraph Filter
open scoped Classical Topology

namespace Erdos600.Structural

variable {n r : ℕ}

theorem linear_pages {V : Type} [Fintype V] {G : SimpleGraph V} (h : G.LocallyLinear) :
    ∀ ⦃x y⦄, G.Adj x y → (pages G x y).Nonempty ∧ (pages G x y).card < 2 := by
  intro x y he
  rw [← card_pos,pages_card he]
  obtain ⟨s,hs,hx,hy⟩ := h.2 he
  have hh : s ∈ G.trianglesContaining s(x,y) := mem_filter.mpr
    ⟨mem_cliqueFinset_iff.mpr hs,by simp [Sym2.toFinset_mk_eq,subset_iff,hx,hy]⟩
  refine ⟨card_pos.mpr ⟨s,hh⟩, Nat.lt_succ_iff.mpr (card_le_one.mpr ?_)⟩
  intro a ha b hb
  by_contra hn
  obtain ⟨ha,hsub⟩ := mem_filter.mp ha
  obtain ⟨hb,hsub'⟩ := mem_filter.mp hb
  rw [Sym2.toFinset_mk_eq] at hsub hsub'
  have hi := h.1 (mem_cliqueFinset_iff.mp ha) (mem_cliqueFinset_iff.mp hb) hn
  exact he.ne (hi ⟨hsub (by simp), hsub' (by simp)⟩ ⟨hsub (by simp),hsub' (by simp)⟩)

open SimpleGraph.TripartiteFromTriangles

theorem roth_pattern (m : ℕ) :
    ∃ t : Finset (Fin m × Fin (2*m) × Fin (3*m)), (graph t).LocallyLinear ∧
      (graph t).edgeFinset.card = 3*m*rothNumberNat m := by
  obtain ⟨D,hD,hd,hap⟩ := rothNumberNat_spec m
  let f : Fin m × D → Fin m × Fin (2*m) × Fin (3*m) := fun p =>
    have hh := mem_range.mp (hD p.2.property)
    (p.1, ⟨p.1.val + p.2.val,by omega⟩,⟨p.1.val + 2*p.2.val,by omega⟩)
  let t := univ.image f
  have hf : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    simp [f,Fin.ext_iff] at he
    grind
  have ht (a b c) (h : (a,b,c) ∈ t) :
      ∃ d ∈ D, b.val = a.val + d ∧ c.val = a.val + 2*d := by
    obtain ⟨⟨x,y⟩,_,he⟩ := mem_image.mp h
    simp [f,Fin.ext_iff] at he
    exact ⟨y.val,y.property,by omega,by omega⟩
  let _ : ExplicitDisjoint t := by
    constructor <;> intro _ _ _ _ ha hb <;>
      obtain ⟨u,_,hu,hu'⟩ := ht _ _ _ ha <;>
      obtain ⟨v,_,hv,hv'⟩ := ht _ _ _ hb <;>
      apply Fin.ext <;> omega
  let _ : NoAccidental t := by
    constructor
    intro a a' b b' c c' h₁ h₂ h₃
    obtain ⟨u,hu,hu₁,hu₂⟩ := ht _ _ _ h₁
    obtain ⟨v,hv,hv₁,hv₂⟩ := ht _ _ _ h₂
    obtain ⟨w,hw,hw₁,hw₂⟩ := ht _ _ _ h₃
    have := hap hu hv hw (by omega)
    exact .inl (Fin.ext (by omega))
  refine ⟨t,locallyLinear t,?_⟩
  rw [(locallyLinear t).card_edgeFinset,card_triangles]
  simp only [t,card_image_of_injective _ hf,card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_coe,hd,mul_assoc]

theorem roth_lower (m : ℕ) (hn : 6*m ≤ n) : 3*m*rothNumberNat m < eFunction n 2 := by
  obtain ⟨t,ht,hc⟩ := roth_pattern m
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin m ⊕ Fin (2*m) ⊕ Fin (3*m)) (β := Fin n) (by simp; omega)
  have ha : Admissible ((graph t).map e) 2 := linear_pages (ht.map e)
  have h : ((graph t).map e).edgeFinset.card < eFunction n 2 := by
    convert! ha.lt_threshold using 2; congr 1; exact Subsingleton.elim _ _
  rwa [card_edgeFinset_map,hc] at h


open Real in
theorem large_roth (h : ℕ) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ m : ℕ in atTop, C * (m : ℝ)^(2*h) <
      m * ((m : ℝ)*rothNumberNat m)^h := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_gt_atTop (2*log C)),
    ht.eventually (eventually_gt_atTop ((8*(h : ℝ))^2))] with m hm hc' hb
  change 2*log C < log m at hc'
  change (8*(h : ℝ))^2 < log m at hb
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hl := le_sqrt_of_sq_le hb.le
  have hs : C < m * exp (-4 * √(log m)) ^ h := by
    rw [← exp_nat_mul,← exp_log hm', log_exp, ← exp_add,← exp_log hc,exp_lt_exp]
    nlinarith only [hc',sq_sqrt (show 0 ≤ log m from (sq_nonneg _).trans hb.le),
      mul_le_mul_of_nonneg_right hl (sqrt_nonneg (log m))]
  calc
    _ < (m * exp (-4 * √(log m)) ^ h) * (m : ℝ)^(2*h) :=
      mul_lt_mul_of_pos_right hs (by positivity)
    _ = m * ((m : ℝ)*(m * exp (-4 * √(log m))))^h := by
      rw [pow_mul, ← mul_assoc (m : ℝ) m, mul_pow, sq]
      ring
    _ ≤ _ := by gcongr; exact Behrend.roth_lower_bound

/-- A polynomial form of the Behrend lower bound, sufficient for every
fixed complete bipartite graph. -/
theorem almost_quadratic (hr : 2 ≤ r) (h C : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * n^(2*h) < n * (eFunction n r - 1)^h := by
  have ht : Tendsto (fun n : ℕ => n/6) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (6*b)] with n hn
    omega
  filter_upwards [eventually_ge_atTop 6,
    ht.eventually (large_roth h (show 0 < ((C+1 : ℕ) : ℝ) * 12^(2*h) by positivity))]
      with n hn hb
  let m := n / 6
  have hb' : (C+1)*12^(2*h)*m^(2*h) < m * (m*rothNumberNat m)^h := by
    exact_mod_cast hb
  have hu := roth_lower (n := n) m (by unfold m; omega)
  have := threshold_mono (n := n) hr
  have h₁ : n ≤ 12*m := by unfold m; omega
  have h₂ : m ≤ n := by unfold m; omega
  have h₃ : m*rothNumberNat m ≤ eFunction n r-1 := by rw [mul_assoc] at hu; omega
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hb' ?_)
  · rw [mul_assoc,← mul_pow]
    gcongr
    omega
  · gcongr

end Erdos600.Structural

/-! ## Deterministic growth by duplicating a selected set -/

open Finset SimpleGraph Filter
open scoped Classical Topology

namespace Erdos600.Structural

variable {n r l : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}

noncomputable def plusMap (e : Fin (n+l) ≃ Fin n ⊕ C) (x : Fin (n+l)) : Fin n :=
  Sum.elim id Subtype.val (e x)

noncomputable def expand (G : SimpleGraph (Fin n)) (e : Fin (n+l) ≃ Fin n ⊕ C) :=
  G.comap (plusMap e)

theorem plusMap_sum (e : Fin (n+l) ≃ Fin n ⊕ C) (f : Fin n → ℤ) :
    ∑ y, f (plusMap e y) = (∑ y, f y) + ∑ y ∈ C, f y := by
  let F : Fin n ⊕ C → ℤ := fun t => f (Sum.elim id Subtype.val t)
  change ∑ y, F (e y) = _
  rw [Equiv.sum_comp e F,Fintype.sum_sum_type,← sum_attach C]
  rfl

theorem admissible_expand (hg : Admissible G r) (ht : Thin G C)
    (e : Fin (n+l) ≃ Fin n ⊕ C) :
    Admissible (expand G e) (r+1) := by
  intro a b hab
  let S := pages G (plusMap e a) (plusMap e b)
  have he : pages (expand G e) a b =
      univ.filter (fun z => plusMap e z ∈ S) := by
    ext z
    simp [expand,comap_adj,S]
  have hc := plusMap_sum e (fun y => if y ∈ S then 1 else 0)
  simp only [sum_boole,filter_mem_eq_inter,univ_inter] at hc
  rw [he,← card_pos]
  have ha : G.Adj (plusMap e a) (plusMap e b) := hab
  have h₁ : 0 < S.card := card_pos.mpr (hg ha).1
  have h₂ : S.card < r := (hg ha).2
  have h₃ : (C ∩ S).card ≤ 1 := by rw [inter_comm]; exact ht ha
  omega

theorem expand_mass (G : SimpleGraph (Fin n)) (e : Fin (n+l) ≃ Fin n ⊕ C) :
    mass (expand G e) univ univ =
      mass G univ univ + 2 * mass G C univ + mass G C C := by
  have hs : mass (expand G e) univ univ =
      mass G univ univ + mass G C univ + (mass G univ C + mass G C C) := by
    have hrow (y : Fin (n+l)) :
        ∑ z, entry (expand G e) y z =
          (∑ z, entry G (plusMap e y) z) + ∑ z ∈ C, entry G (plusMap e y) z :=
      plusMap_sum e (entry G (plusMap e y))
    unfold mass
    simp_rw [hrow,sum_add_distrib]
    rw [plusMap_sum e (fun y => ∑ z, entry G y z),plusMap_sum e (fun y => ∑ z ∈ C, entry G y z)]
  rw [hs,mass_swap G univ C]
  ring

theorem expand_gain (hg : Admissible G r) (ht : Thin G C) (hc : C.card = l) :
    2*(G.edgeFinset.card : ℤ) + 2*mass G C univ + mass G C C ≤
      2*((eFunction (n+l) (r+1) - 1 : ℕ) : ℤ) := by
  let e : Fin (n+l) ≃ Fin n ⊕ C := Fintype.equivOfCardEq (by simp [hc])
  have ha := (admissible_expand hg ht e).lt_threshold
  have hm := expand_mass G e
  rw [mass_edges,mass_edges] at hm
  omega

theorem thin_two (hg : Admissible G 2) (C : Finset (Fin n)) : Thin G C :=
  fun _ _ h => (card_le_card inter_subset_left).trans (Nat.le_of_lt_succ (hg h).2)


theorem mass_row (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    mass G A B = ↑(∑ x ∈ A, (B.filter (G.Adj x)).card) := by
  simp [mass,entry]

theorem row_sum_swap (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    (∑ x ∈ A, (B.filter (G.Adj x)).card) = ∑ y ∈ B, (A.filter (G.Adj y)).card := by
  have h := mass_swap G A B
  rw [mass_row,mass_row] at h
  exact_mod_cast h

theorem dense_rows (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) (L : ℕ)
    (hh : 3 * (n : ℤ) * L < mass G H H) :
    ∃ B ⊆ H, L < B.card ∧ ∀ x ∈ B, 2*L ≤ (H.filter (G.Adj x)).card := by
  let d := fun x => (H.filter (G.Adj x)).card
  let B := H.filter (fun x => 2*L ≤ d x)
  have hb : B ⊆ H := filter_subset ..
  refine ⟨B,hb,?_,fun _ hx => (mem_filter.mp hx).2⟩
  have h₁ : ∑ x ∈ B, d x ≤ B.card * n := by
    exact (sum_le_card_nsmul B d n (fun x _ => by simpa using (card_le_univ (H.filter (G.Adj x)))))
  have h₂ : ∑ x ∈ H \ B, d x ≤ n * (2*L) := by
    refine le_trans (sum_le_card_nsmul _ _ (2*L) ?_) ?_
    · intro x hx
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
      exact le_of_not_ge (fun h => hx' (mem_filter.mpr ⟨hx,h⟩))
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by simpa using card_le_univ (H \ B))
  rw [mass_row] at hh
  have h₃ : 3*n*L < ∑ x ∈ H, d x := by exact_mod_cast hh
  rw [← sum_sdiff hb] at h₃
  by_contra! h
  nlinarith only [h₁,h₂,h₃,Nat.mul_le_mul_right n h]

theorem common_rows (G : SimpleGraph (Fin n)) {H B : Finset (Fin n)} {k L : ℕ}
    (_hn : 0 < n) (hk : k ≤ L) (hb : L < B.card)
    (hd : ∀ x ∈ B, 2*L ≤ (H.filter (G.Adj x)).card) (hl : 0 < L)
    (i : ℕ) (hi : i ≤ k) :
    ∃ A ⊆ H, A.card = i ∧ ∃ S ⊆ B, L^(i+1) ≤ n^i*S.card ∧
      ∀ a ∈ A, ∀ b ∈ S, G.Adj a b := by
  induction i with
  | zero => exact ⟨∅,empty_subset _,rfl,B,Subset.rfl,by simpa using hb.le,by simp⟩
  | succ i ih =>
    obtain ⟨A,ha,hc,S,hs,hb',had⟩ := ih (by omega)
    have h₁ : S.card*L ≤ ∑ y ∈ H \ A, (S.filter (G.Adj y)).card := by
      rw [row_sum_swap,← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro x hx
      have := hd x (hs hx)
      have hsub : H.filter (G.Adj x) ⊆ ((H \ A).filter (G.Adj x)) ∪ A := by
        intro y hy
        obtain ⟨hhy,hxy⟩ := mem_filter.mp hy
        by_cases hy' : y ∈ A
        · exact mem_union_right _ hy'
        exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hhy,hy'⟩, hxy⟩)
      have := (card_le_card hsub).trans (card_union_le _ _)
      omega
    have hne : (H \ A).Nonempty := by
      by_contra! h
      rw [h,sum_empty] at h₁
      have h' : 0 < n^i*S.card := lt_of_lt_of_le (by positivity) hb'
      have hs' := Nat.pos_of_mul_pos_left h'
      exact (Nat.mul_pos hs' hl).not_ge h₁
    obtain ⟨y,hy,hy'⟩ := exists_max_image (H \ A) (fun z => (S.filter (G.Adj z)).card) hne
    obtain ⟨hy,hya⟩ := mem_sdiff.mp hy
    refine ⟨insert y A,insert_subset hy ha,by rw [card_insert_of_notMem hya,hc],
      S.filter (G.Adj y),(filter_subset ..).trans hs,?_,?_⟩
    · have h₂ := h₁.trans (sum_le_card_nsmul _ _ _ hy')
      rw [smul_eq_mul] at h₂
      have h₃ := h₂.trans (Nat.mul_le_mul_right _ (show (H \ A).card ≤ n by
        simpa using card_le_univ (H \ A)))
      calc
        _ = L^(i+1)*L := pow_succ _ _
        _ ≤ (n^i*S.card)*L := Nat.mul_le_mul_right L hb'
        _ = n^i*(S.card*L) := by ring
        _ ≤ n^i*(n*(S.filter (G.Adj y)).card) := Nat.mul_le_mul_left _ h₃
        _ = _ := by ring
    · intro a ha' b hb''
      rcases mem_insert.mp ha' with rfl | ha''
      · exact (mem_filter.mp hb'').2
      exact had a ha'' b (mem_filter.mp hb'').1

theorem dense_rectangle (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) {k L : ℕ}
    (hn : 0 < n) (hk : k ≤ L) (hl : 0 < L)
    (hh : 3 * (n : ℤ) * L < mass G H H) (hs : k*n^k ≤ L^(k+1)) :
    ∃ A ⊆ H, A.card = k ∧ ∃ B ⊆ H, B.card = k ∧ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
  obtain ⟨D,hd,hc,hD⟩ := dense_rows G H L hh
  obtain ⟨A,ha,ha',S,hS,hc',had⟩ := common_rows G hn hk hc hD hl k le_rfl
  have h : k ≤ S.card := Nat.le_of_mul_le_mul_left
    (by rw [mul_comm _ k]; exact hs.trans hc') (by positivity : 0 < n^k)
  obtain ⟨B,hb,hb'⟩ := exists_subset_card_eq h
  exact ⟨A,ha,ha',B,hb.trans (hS.trans hd),hb',fun a ha b hb' => had a ha b (hb hb')⟩


noncomputable def excess (G : SimpleGraph (Fin n)) (x : Fin n) : ℤ :=
  (n : ℤ) * G.degree x - 2*G.edgeFinset.card

theorem excess_sum (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    ∑ x ∈ A, excess G x =
      (n : ℤ)*mass G A univ - A.card*(2*(G.edgeFinset.card : ℤ)) := by
  simp [excess,mass_degree,sum_sub_distrib,mul_sum]

theorem mass_compl_bound (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    2*(G.edgeFinset.card : ℤ) ≤ mass G A A + 2*mass G Aᶜ univ := by
  have h (S T : Finset (Fin n)) :
      mass G S T + mass G Sᶜ T = mass G univ T := sum_add_sum_compl S _
  have h₁ := h A univ
  have h₂ := h A A
  have h₃ := h A Aᶜ
  rw [mass_edges] at h₁
  rw [mass_swap G univ A] at h₂
  rw [mass_swap G A Aᶜ,mass_swap G univ Aᶜ] at h₃
  have := mass_nonneg G Aᶜ Aᶜ
  omega

theorem near_average (G : SimpleGraph (Fin n)) {t : ℕ} (ht : 0 < t)
    (hn : 16*t ≤ n) (hm : 256*t*n ≤ G.edgeFinset.card)
    (hbad : ∀ C : Finset (Fin n), C.card = 16*t →
      ∑ x ∈ C, excess G x < 16*(n : ℤ)*t^2) :
    ∃ H, (G.edgeFinset.card : ℤ) ≤ 2*mass G H H ∧
      ∀ x ∈ H, -(2*(n : ℤ)*t) ≤ excess G x := by
  let T := univ.filter (fun x => (n : ℤ)*t ≤ excess G x)
  have hc : T.card ≤ 16*t := by
    by_contra! h
    obtain ⟨C,hC,hc⟩ := exists_subset_card_eq h.le
    apply (hbad C hc).not_ge
    calc
      _ = ∑ _x ∈ C, (n : ℤ)*t := by rw [sum_const,nsmul_eq_mul,hc]; push_cast; ring
      _ ≤ _ := sum_le_sum (fun _ hx => (mem_filter.mp (hC hx)).2)
  obtain ⟨U,hu,hU⟩ := exists_superset_card_eq hc (by simpa using hn)
  let B := Uᶜ.filter (fun x => excess G x < -(2*(n : ℤ)*t))
  have hb : B ⊆ Uᶜ := filter_subset ..
  let H := Uᶜ \ B
  have hE : ∑ x ∈ H, excess G x ≤ (H.card : ℤ) * ((n : ℤ)*t) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    exact le_of_not_ge (fun h => mem_compl.mp (mem_sdiff.mp hx).1
      (hu (mem_filter.mpr ⟨mem_univ _,h⟩)))
  have hB : ∑ x ∈ B, excess G x ≤ (B.card : ℤ) * (-(2*(n : ℤ)*t)) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum (fun _ hx => (mem_filter.mp hx).2.le)
  have hpart : (∑ x ∈ H, excess G x) + (∑ x ∈ B, excess G x) +
      (∑ x ∈ U, excess G x) = 0 := by
    unfold H
    rw [sum_sdiff hb,add_comm,sum_add_sum_compl,excess_sum,mass_edges,card_univ,
      Fintype.card_fin]; ring
  have hch : (H.card : ℤ) + B.card + 16*t = n := by
    have := card_sdiff_add_card_eq_card hb
    rw [card_compl,Fintype.card_fin,hU] at this
    unfold H; omega
  have hn' : 0 < n := by omega
  have hbc : (3 : ℤ) * B.card ≤ n := by
    apply le_of_mul_le_mul_right _ (show (0 : ℤ) < n * (t : ℤ) by positivity)
    linarith only [hE,hB,hpart,hbad U hU,congrArg (fun z : ℤ => z * (n : ℤ)*t) hch]
  have hb' : (3 : ℤ)*mass G B univ ≤ 2*G.edgeFinset.card := by
    rw [excess_sum] at hB
    apply le_of_mul_le_mul_right _ (show (0 : ℤ) < n by positivity)
    nlinarith only [hB,mul_le_mul_of_nonneg_right hbc
      (show (0 : ℤ) ≤ G.edgeFinset.card by positivity),
      show (0 : ℤ) ≤ B.card * ((n : ℤ)*t) by positivity]
  have hu' : (16 : ℤ)*mass G U univ ≤ G.edgeFinset.card := by
    rw [mass_degree]
    have hupper := sum_le_card_nsmul U (fun x => (G.degree x : ℤ)) (n : ℤ)
      (fun x _ => by exact_mod_cast (show G.degree x ≤ n by
        simpa using (card_le_univ (G.neighborFinset x))))
    rw [nsmul_eq_mul,hU] at hupper
    push_cast at hupper
    have hm' : (256 : ℤ)*t*n ≤ G.edgeFinset.card := by exact_mod_cast hm
    linarith
  have hm' : mass G Hᶜ univ = mass G U univ + mass G B univ := by
    have h1 : mass G H univ + mass G B univ = mass G Uᶜ univ := sum_sdiff hb
    have h2 : mass G H univ + mass G Hᶜ univ = mass G univ univ :=
      sum_add_sum_compl H _
    have h3 : mass G U univ + mass G Uᶜ univ = mass G univ univ :=
      sum_add_sum_compl U _
    omega
  refine ⟨H,?_,?_⟩
  · linarith only [hb',hu',hm',mass_compl_bound G H,Nat.cast_nonneg (α := ℤ) G.edgeFinset.card]
  · intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    exact le_of_not_gt (fun he => hx' (mem_filter.mpr ⟨hx,he⟩))


theorem mass_union_left {A B : Finset (Fin n)} (G : SimpleGraph (Fin n))
    (h : Disjoint A B) (C : Finset (Fin n)) :
    mass G (A ∪ B) C = mass G A C + mass G B C := sum_union h

theorem rectangle_mass {A B : Finset (Fin n)}
    (hab : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    Disjoint A B ∧ 2*(A.card : ℤ)*B.card ≤ mass G (A ∪ B) (A ∪ B) := by
  have hd : Disjoint A B := Finset.disjoint_left.mpr
    (fun {_} ha hb => (hab _ ha _ hb).ne rfl)
  have he : mass G A B = (A.card : ℤ)*B.card := by
    rw [mass_row]
    have h₁ : ∑ x ∈ A, (B.filter (G.Adj x)).card = ∑ _x ∈ A, B.card := by
      exact sum_congr rfl (fun x hx => by rw [filter_true_of_mem (hab x hx)])
    simp [h₁]
  refine ⟨hd,?_⟩
  rw [mass_union_left G hd,mass_swap G A,mass_swap G B (A ∪ B),
    mass_union_left G hd,mass_union_left G hd,mass_swap G B A,he]
  linarith only [mass_nonneg G A A,mass_nonneg G B B]

theorem clone_score (G : SimpleGraph (Fin n)) {t L : ℕ} (ht : 0 < t)
    (hn : 16*t ≤ n) (hm : 256*t*n ≤ G.edgeFinset.card)
    (hl : 8*t ≤ L) (hh : 6*n*L < G.edgeFinset.card)
    (hs : 8*t*n^(8*t) ≤ L^(8*t+1)) :
    ∃ C : Finset (Fin n), C.card = 16*t ∧
      32*(n : ℤ)*t^2 ≤ 2*(∑ x ∈ C, excess G x) + (n : ℤ)*mass G C C := by
  by_cases h : ∃ C : Finset (Fin n), C.card = 16*t ∧
      16*(n : ℤ)*t^2 ≤ ∑ x ∈ C, excess G x
  · obtain ⟨C,hc,hC⟩ := h
    refine ⟨C,hc,?_⟩
    linarith only [hC,mul_nonneg (Nat.cast_nonneg (α := ℤ) n) (mass_nonneg G C C)]
  push Not at h
  obtain ⟨H,hH,hex⟩ := near_average G ht hn hm h
  have hhi : 3*(n : ℤ)*L < mass G H H := by
    have hh' : 6*(n : ℤ)*L < G.edgeFinset.card := by exact_mod_cast hh
    linarith
  obtain ⟨A,ha,hA,B,hb,hB,hab⟩ := dense_rectangle G H (by omega) hl (by omega) hhi hs
  obtain ⟨hd,hmass⟩ := rectangle_mass hab
  have hcard : (A ∪ B).card = 16*t := by rw [card_union_of_disjoint hd]; omega
  have he : ∑ _x ∈ A ∪ B, -(2*(n : ℤ)*t) ≤ ∑ x ∈ A ∪ B, excess G x :=
    sum_le_sum (fun x hx => hex x (union_subset ha hb hx))
  rw [sum_const,nsmul_eq_mul,hcard] at he
  rw [hA,hB] at hmass
  push_cast at he hmass
  refine ⟨A ∪ B,hcard,?_⟩
  linarith only [he,mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg (α := ℤ) n),
    show (0 : ℤ) ≤ n * (t : ℤ)^2 by positivity]

theorem gain_bump (hg : Admissible G 2) {t L : ℕ} (ht : 0 < t)
    (hn : 16*t ≤ n) (hm : 256*t*n ≤ G.edgeFinset.card)
    (hl : 8*t ≤ L) (hh : 6*n*L < G.edgeFinset.card)
    (hs : 8*t*n^(8*t) ≤ L^(8*t+1)) :
    n*G.edgeFinset.card + 32*t*G.edgeFinset.card + 16*n*t^2 ≤
      n*(eFunction (n+16*t) 3 - 1) := by
  obtain ⟨C,hc,hC⟩ := clone_score G ht hn hm hl hh hs
  have he := expand_gain hg (thin_two hg C) hc
  rw [excess_sum,hc] at hC
  push_cast at hC
  have h' : (n : ℤ)*G.edgeFinset.card + 32*t*(G.edgeFinset.card : ℤ) + 16*n*(t : ℤ)^2 ≤
      (n : ℤ)*((eFunction (n+16*t) 3 - 1 : ℕ) : ℤ) := by
    linarith only [hC,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℤ) n)]
  exact_mod_cast h'


theorem scale_rows {m k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hm : 32*k*n ≤ m)
    (hl : k*16^(k+1)*n^(2*(k+1)) < n*m^(k+1)) :
    ∃ L, k ≤ L ∧ 6*n*L < m ∧ k*n^k ≤ L^(k+1) := by
  let L := m / (8*n)
  have h₁ : k ≤ L := (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith)
  have h₂ : L * (8*n) ≤ m := Nat.div_mul_le_self ..
  have h₃ : m ≤ 16*n*L := by
    have hh : m < (L+1)*(8*n) := (Nat.div_lt_iff_lt_mul (by positivity)).mp (by
      change L < L+1; omega)
    nlinarith [Nat.mul_le_mul_right n (show 1 ≤ L by omega)]
  refine ⟨L,h₁,by nlinarith [Nat.mul_pos hn (show 0 < L by omega)],?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n*(16*n)^(k+1) by positivity)
  calc
    _ = k*16^(k+1)*n^(2*(k+1)) := by
      rw [mul_pow,pow_mul,pow_succ,pow_succ]
      ring
    _ ≤ n*m^(k+1) := hl.le
    _ ≤ n*(16*n*L)^(k+1) := by gcongr
    _ = _ := by rw [mul_pow (16*n) L,mul_assoc]

/-- At each fixed stride a deterministic selection of vertices beats
quadratic rescaling by a positive constant times the square of the stride. -/
theorem square_bump {t : ℕ} (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop,
      (n+16*t)^2*(eFunction n 2 - 1) + 8*n^2*t^2 ≤
        n^2*(eFunction (n+16*t) 3 - 1) := by
  filter_upwards [eventually_ge_atTop (16*t),almost_quadratic (le_refl 2) 1 (256*t),
    almost_quadratic (le_refl 2) (8*t+1) (8*t*16^(8*t+1)),
    sparse 2 (show (0 : ℝ) < 1/32 by norm_num)] with n hn hm hl hs
  obtain ⟨G,hg,he⟩ := extremizer n 2
  rw [← he,Nat.add_sub_cancel] at hm hl ⊢
  have hn' : 0 < n := by omega
  have hm' : 256*t*n ≤ G.edgeFinset.card := by
    apply Nat.le_of_mul_le_mul_left _ hn'
    rw [pow_one] at hm
    convert! hm.le using 1
    ring
  obtain ⟨L,h₁,h₂,h₃⟩ := scale_rows hn' (show 0 < 8*t by positivity)
    (m := G.edgeFinset.card) (by linarith) hl
  have hb := gain_bump hg ht hn hm' h₁ h₂ h₃
  have hsmall : 32*G.edgeFinset.card ≤ n^2 := by
    have hh : 32*(G.edgeFinset.card : ℝ) ≤ (n : ℝ)^2 := by linarith [hs G hg]
    exact_mod_cast hh
  linarith only [Nat.mul_le_mul_left n hb,Nat.mul_le_mul_left (t^2) hsmall]

theorem record_of_small_gap {t : ℕ} (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop,
      eFunction (n+16*t) 3 ≤ eFunction (n+16*t) 2 + 4*t^2 →
      (n+16*t)^2*(eFunction n 2 - 1) + 4*n^2*t^2 ≤
        n^2*(eFunction (n+16*t) 2 - 1) := by
  filter_upwards [square_bump ht] with n hn h
  have hh : eFunction (n+16*t) 3 - 1 ≤ eFunction (n+16*t) 2 - 1 + 4*t^2 := by omega
  linarith only [hn,Nat.mul_le_mul_left (n^2) hh]

end Erdos600.Structural

/-! ## Replacing an isolated family of triangles by a finite graph -/

open Finset SimpleGraph Filter
open scoped Classical Topology

namespace Erdos600.Structural

variable {n r l q : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
variable {α : Type} [Fintype α] {p : α ↪ Fin n} {R : α → α → Bool}

def tips (R : α → α → Bool) (x y : α) : Finset α :=
  univ.filter (fun z => R x z && R y z)

def weight (R : α → α → Bool) : ℕ :=
  ∑ x, ∑ y, if R x y then 1 else 0

def pattern (R : α → α → Bool) (r : ℕ) : Prop :=
  ∀ x y, R x y = true → R y x = true ∧ 0 < (tips R x y).card ∧ (tips R x y).card < r

def Closed (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Prop :=
  ∀ ⦃a b⦄, a ∈ A → b ∈ A → G.Adj a b → pages G a b ⊆ A

def Outside (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (r : ℕ) : Prop :=
  ∀ ⦃a b⦄, G.Adj a b → ¬(a ∈ A ∧ b ∈ A) →
    (pages G a b).Nonempty ∧ (pages G a b).card < r

def patch (G : SimpleGraph (Fin n)) (p : α ↪ Fin n) (R : α → α → Bool) :
    SimpleGraph (Fin n) where
  Adj a b := G.Adj a b ∧ ∀ x y, p x = a → p y = b → R x y = true ∧ R y x = true
  symm := by
    constructor
    intro a b h
    exact ⟨h.1.symm,fun x y hx hy => (h.2 y x hy hx).symm⟩
  loopless := by constructor; intro a h; exact h.1.ne rfl

theorem patch_inside (hr : pattern R r) (ht : ∀ x y, R x y = true → G.Adj (p x) (p y))
    (x y : α) : (patch G p R).Adj (p x) (p y) ↔ R x y = true := by
  refine ⟨fun h => (h.2 x y rfl rfl).1,fun h => ⟨ht x y h,?_⟩⟩
  intro a b ha hb
  rw [p.injective ha,p.injective hb]
  exact ⟨h,(hr _ _ h).1⟩

theorem patch_outside {a b : Fin n} (h : ¬(a ∈ univ.map p ∧ b ∈ univ.map p)) :
    (patch G p R).Adj a b ↔ G.Adj a b := by
  refine ⟨And.left,fun hab => ⟨hab,?_⟩⟩
  intro x y hx hy
  exact (h ⟨mem_map.mpr ⟨_,mem_univ _,hx⟩,mem_map.mpr ⟨_,mem_univ _,hy⟩⟩).elim

theorem patch_admissible (hr : pattern R r) (ht : ∀ x y, R x y = true → G.Adj (p x) (p y))
    (hc : Closed G (univ.map p)) (ho : Outside G (univ.map p) r) :
    Admissible (patch G p R) r := by
  intro a b hab
  by_cases hin : a ∈ univ.map p ∧ b ∈ univ.map p
  · obtain ⟨x,_,rfl⟩ := mem_map.mp hin.1
    obtain ⟨y,_,rfl⟩ := mem_map.mp hin.2
    have he := (patch_inside hr ht _ _).mp hab
    have hp : pages (patch G p R) (p x) (p y) = (tips R x y).map p := by
      ext z
      constructor
      · intro hz
        have hmem := hc hin.1 hin.2 hab.1 (pages_mono (G := patch G p R) (fun _ _ h => h.1) hz)
        obtain ⟨u,_,rfl⟩ := mem_map.mp hmem
        refine mem_map.mpr ⟨u,?_,rfl⟩
        simpa [tips,patch_inside hr ht] using hz
      intro hz
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
      simpa [tips,patch_inside hr ht] using hu
    rw [hp,← card_pos,card_map]
    exact (hr x y he).2
  obtain ⟨⟨z,hz⟩,hu⟩ := ho hab.1 hin
  refine ⟨⟨z,?_⟩,(card_le_card (pages_mono (G := patch G p R) (fun _ _ h => h.1))).trans_lt hu⟩
  obtain ⟨ha,hb⟩ := mem_pages.mp hz
  apply mem_pages.mpr
  constructor
  · apply (patch_outside _).mpr ha
    intro h
    exact hin ⟨h.1,hc h.1 h.2 ha (mem_pages.mpr ⟨hab.1,hb.symm⟩)⟩
  · apply (patch_outside _).mpr hb
    intro h
    exact hin ⟨hc h.1 h.2 hb (mem_pages.mpr ⟨hab.1.symm,ha.symm⟩),h.1⟩

theorem mass_partition (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    mass G univ univ = mass G A A + mass G Aᶜ A + mass G Aᶜ univ := by
  have h₁ : mass G A univ + mass G Aᶜ univ = mass G univ univ := sum_add_sum_compl A _
  have h₂ : mass G A A + mass G Aᶜ A = mass G univ A := sum_add_sum_compl A _
  rw [mass_swap G univ A] at h₂
  omega

theorem patch_mass (hr : pattern R r) (ht : ∀ x y, R x y = true → G.Adj (p x) (p y)) :
    mass (patch G p R) univ univ + mass G (univ.map p) (univ.map p) =
      mass G univ univ + weight R := by
  let A := univ.map p
  have he (B : Finset (Fin n)) : mass (patch G p R) Aᶜ B = mass G Aᶜ B := by
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y _
    have hn : ¬(x ∈ univ.map p ∧ y ∈ univ.map p) := fun h => mem_compl.mp hx h.1
    simp only [entry,patch_outside hn]
  have hi : mass (patch G p R) A A = weight R := by
    unfold A mass weight
    simp only [sum_map,entry,patch_inside hr ht,Nat.cast_sum]
    simp
  rw [mass_partition (patch G p R) A,mass_partition G A,hi,he,he]
  unfold A
  ring


abbrev Doubled (q : ℕ) := Fin q × Bool

noncomputable def innerCopy (e : Fin (n+q) ≃ Fin n ⊕ C) (d : Fin q ≃ C) :
    Doubled q ↪ Fin (n+q) where
  toFun x := e.symm (if x.2 then Sum.inr (d x.1) else Sum.inl (d x.1).val)
  inj' := by
    rintro ⟨x,b⟩ ⟨y,c⟩ h
    cases b <;> cases c <;> simp at h ⊢ <;> exact h

theorem inner_apply (e : Fin (n+q) ≃ Fin n ⊕ C) (d : Fin q ≃ C) (x : Doubled q) :
    innerCopy e d x = e.symm (if x.2 then Sum.inr (d x.1) else Sum.inl (d x.1).val) := rfl

theorem inner_value (e : Fin (n+q) ≃ Fin n ⊕ C) (d : Fin q ≃ C) (x : Doubled q) :
    plusMap e (innerCopy e d x) = (d x.1).val := by
  rcases x with ⟨i,b⟩
  cases b <;> simp [plusMap,inner_apply]

theorem inner_mem (e : Fin (n+q) ≃ Fin n ⊕ C) (d : Fin q ≃ C) (x : Fin (n+q)) :
    x ∈ univ.map (innerCopy e d) ↔ plusMap e x ∈ C := by
  constructor
  · intro h
    obtain ⟨y,_,rfl⟩ := mem_map.mp h
    rw [inner_value]
    exact Subtype.property _
  intro h
  obtain ⟨z,rfl⟩ := e.symm.surjective x
  cases z with
  | inl a =>
    have ha : a ∈ C := by simpa [plusMap] using h
    exact mem_map.mpr ⟨(d.symm ⟨a,ha⟩,false),mem_univ _,by simp [inner_apply]⟩
  | inr b => exact mem_map.mpr ⟨(d.symm b,true),mem_univ _,by simp [inner_apply]⟩

theorem inner_mass (G : SimpleGraph (Fin n)) (e : Fin (n+q) ≃ Fin n ⊕ C) (d : Fin q ≃ C) :
    mass (expand G e) (univ.map (innerCopy e d)) (univ.map (innerCopy e d)) =
      4*mass G C C := by
  have ds (F : Fin n → ℤ) :
      ∑ i : Doubled q, F (plusMap e (innerCopy e d i)) = 2*∑ x ∈ C, F x := by
    simp_rw [inner_value]
    rw [Fintype.sum_prod_type,← sum_attach C]
    simp only [Fintype.sum_bool,← two_mul]
    rw [← mul_sum]
    exact congrArg (fun z : ℤ => 2*z) (Equiv.sum_comp d (fun x => F x.val))
  have he (x y : Fin (n+q)) : entry (expand G e) x y =
      entry G (plusMap e x) (plusMap e y) := rfl
  unfold mass
  simp only [sum_map,he]
  simp_rw [ds (entry G _)]
  rw [← mul_sum,ds (fun x => ∑ y ∈ C, entry G x y)]
  ring

theorem expand_patch (hg : Admissible G r) (hc : Closed G C)
    (ht : ∀ ⦃a b⦄, G.Adj a b → ¬(a ∈ C ∧ b ∈ C) → (pages G a b ∩ C).card ≤ 1)
    (d : Fin q ≃ C) {T : Doubled q → Doubled q → Bool}
    (hr : pattern T (r+1))
    (hs : ∀ x y, T x y = true → G.Adj (d x.1).val (d y.1).val) :
    2*(G.edgeFinset.card : ℤ) + 2*mass G C univ + weight T ≤
      2*((eFunction (n+q) (r+1) - 1 : ℕ) : ℤ) + 3*mass G C C := by
  have hd : C.card = q := by simpa using (Fintype.card_congr d).symm
  let e : Fin (n+q) ≃ Fin n ⊕ C := Fintype.equivOfCardEq (by simp [hd])
  let p := innerCopy e d
  let K := expand G e
  have hi : ∀ x y, T x y = true → K.Adj (p x) (p y) := by
    intro x y h
    change G.Adj (plusMap e (innerCopy e d x)) (plusMap e (innerCopy e d y))
    rw [inner_value,inner_value]
    exact hs x y h
  have hclosed : Closed K (univ.map p) := by
    intro a b ha hb hab z hz
    obtain ⟨hx,hy⟩ := mem_pages.mp hz
    exact (inner_mem e d _).mpr (hc ((inner_mem e d _).mp ha)
      ((inner_mem e d _).mp hb) hab (mem_pages.mpr ⟨hx,hy⟩))
  have ho : Outside K (univ.map p) (r+1) := by
    intro a b hab hn
    let S := pages G (plusMap e a) (plusMap e b)
    have he : pages K a b = univ.filter (fun z => plusMap e z ∈ S) := by
      ext z; simp [K,expand,comap_adj,S]
    have hsum := plusMap_sum e (fun y => if y ∈ S then 1 else 0)
    simp only [sum_boole,filter_mem_eq_inter,univ_inter] at hsum
    rw [he,← card_pos]
    have ha : G.Adj (plusMap e a) (plusMap e b) := hab
    have h₁ : 0 < S.card := card_pos.mpr (hg ha).1
    have h₂ : S.card < r := (hg ha).2
    have h₃ : (C ∩ S).card ≤ 1 := by
      rw [inter_comm]
      exact ht ha (fun h => hn ⟨(inner_mem e d _).mpr h.1,(inner_mem e d _).mpr h.2⟩)
    omega
  have hl := (patch_admissible hr hi hclosed ho).lt_threshold
  have h₁ := patch_mass hr hi
  have h₂ := expand_mass G e
  have h₃ := inner_mass G e d
  change mass K (univ.map p) (univ.map p) = _ at h₃
  change mass K univ univ = _ at h₂
  rw [mass_edges,mass_edges] at h₂
  rw [mass_edges,mass_edges] at h₁
  omega


theorem clique_closed (hg : Admissible G r) (hc : C.card = r+1)
    (hcl : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b) : Closed G C := by
  intro a b ha hb he
  have hsub : C \ {a,b} ⊆ pages G a b := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    simp only [mem_insert,mem_singleton,not_or] at hn
    exact mem_pages.mpr ⟨hcl _ ha _ hx (Ne.symm hn.1),hcl _ hb _ hx (Ne.symm hn.2)⟩
  have hs : ({a,b} : Finset _ ) ⊆ C := by simp [subset_iff,ha,hb]
  have h := card_sdiff_add_card_eq_card hs
  rw [show ({a,b} : Finset _).card = 2 by simp [he.ne]] at h
  have hu := (hg he).2
  rw [← eq_of_subset_of_card_le hsub (by omega)]
  exact sdiff_subset

theorem clique_patch (hg : Admissible G r) (hc : C.card = r+1)
    (hcl : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b)
    {T : Doubled (r+1) → Doubled (r+1) → Bool}
    (hr : pattern T (r+1)) (hpart : ∀ x y, T x y = true → x.1 ≠ y.1) :
    2*(G.edgeFinset.card : ℤ) + 2*mass G C univ + weight T ≤
      2*((eFunction (n+(r+1)) (r+1) - 1 : ℕ) : ℤ) + 3*((r : ℤ)+1)*r := by
  have hclosed := clique_closed hg hc hcl
  have ht : ∀ ⦃a b⦄, G.Adj a b → ¬(a ∈ C ∧ b ∈ C) → (pages G a b ∩ C).card ≤ 1 := by
    intro a b _ h
    apply card_le_one.mpr
    intro x hx y hy
    by_contra hn
    obtain ⟨hx,hx'⟩ := mem_inter.mp hx
    obtain ⟨hy,hy'⟩ := mem_inter.mp hy
    have hh := hclosed hx' hy' (hcl _ hx' _ hy' hn)
    obtain ⟨ha,hb⟩ := mem_pages.mp hx
    obtain ⟨ha',hb'⟩ := mem_pages.mp hy
    exact h ⟨hh (mem_pages.mpr ⟨ha.symm,ha'.symm⟩),hh (mem_pages.mpr ⟨hb.symm,hb'.symm⟩)⟩
  let d : Fin (r+1) ≃ C := Fintype.equivOfCardEq (by simp [hc])
  have hs : ∀ x y, T x y = true → G.Adj (d x.1).val (d y.1).val := by
    intro x y he
    exact hcl _ (Subtype.property _) _ (Subtype.property _)
      (fun h => hpart _ _ he (d.injective (Subtype.ext h)))
  have h := expand_patch hg hclosed ht d hr hs
  have hm : mass G C C = ((r : ℤ)+1)*r := by
    have he (x) (hx : x ∈ C) : (C.filter (G.Adj x)).card = r := by
      have hh : C.filter (G.Adj x) = C.erase x := by
        ext y
        rw [mem_filter,mem_erase]
        exact ⟨fun h => ⟨h.2.ne.symm,h.1⟩,fun h => ⟨h.2,hcl _ hx _ h.2 h.1.symm⟩⟩
      rw [hh,card_erase_of_mem hx,hc,Nat.add_sub_cancel]
    rw [mass_row,sum_congr rfl (fun x hx => he x hx),sum_const,smul_eq_mul,hc]
    push_cast; rfl
  rw [hm] at h
  rwa [mul_assoc (3 : ℤ)]

def cycleFour (x y : Doubled 4) : Bool :=
  decide (x.1 ≠ y.1 ∧ ¬(x.2 = false ∧ y.2 = true ∧ x.1.val < 3 ∧ y.1.val = (x.1.val + 1) % 3) ∧
    ¬(y.2 = false ∧ x.2 = true ∧ y.1.val < 3 ∧ x.1.val = (y.1.val + 1) % 3))

set_option maxHeartbeats 800000 in
theorem cycleFour_check :
    pattern cycleFour 4 ∧ weight cycleFour = 42 ∧
      ∀ x y, cycleFour x y = true → x.1 ≠ y.1 := by
  unfold pattern
  decide

theorem four_gain (hg : Admissible G 3) (hc : C.card = 4)
    (hcl : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b) :
    (G.edgeFinset.card : ℤ) + mass G C univ + 3 < eFunction (n+4) 4 := by
  have h := clique_patch hg hc hcl cycleFour_check.1 cycleFour_check.2.2
  rw [cycleFour_check.2.1] at h
  have := threshold_pos (n+4) 4
  norm_num at h
  omega

end Erdos600.Structural

/-! ## Partial duplication with a deterministic bound for overloaded books -/

open Finset SimpleGraph Filter
open scoped Classical Topology

namespace Erdos600.Structural

variable {n r l : ℕ} {G H : SimpleGraph (Fin n)} {C : Finset (Fin n)}

noncomputable def pairs (P C : Finset (Fin n)) : ℤ :=
  ((P ∩ C).card : ℤ)*((P ∩ C).card-1)

noncomputable def collisions (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : ℤ :=
  ∑ e ∈ G.edgeFinset, pairs (book G e) C

theorem pairs_nonneg (P C : Finset (Fin n)) : 0 ≤ pairs P C := by
  unfold pairs
  by_cases h : (P ∩ C).card = 0
  · simp [h]
  exact mul_nonneg (by positivity) (by omega)

theorem collisions_max (hg : Admissible G r) :
    collisions G univ ≤ (G.edgeFinset.card : ℤ) * (r : ℤ)^2 := by
  unfold collisions
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    have h : (pages G x y).card < r := (hg (mem_edgeFinset.mp he)).2
    unfold pairs
    rw [book_pair,inter_univ]
    have hu : ((pages G x y).card : ℤ) ≤ r := by omega
    nlinarith only [hu,Nat.cast_nonneg (α := ℤ) (pages G x y).card]

theorem mass_mono_graph (h : H ≤ G) (A B : Finset (Fin n)) :
    mass H A B ≤ mass G A B := by
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  have hx : H.Adj x y → G.Adj x y := fun he => h he
  unfold entry
  split_ifs <;> first | decide | grind

theorem repair_lift (hg : Admissible G r) (hc : C.card = l) :
    (G.edgeFinset.card : ℤ) + mass G C univ - 6*r*collisions G C ≤
      ((eFunction (n+l) (r+1) - 1 : ℕ) : ℤ) := by
  let F := G.edgeFinset.filter (fun e => 2 ≤ (book G e ∩ C).card)
  let H := repaired G F
  have hh : Admissible H r := supported_admissible hg (deleteEdges_le _)
  have ht : Thin H C := by
    intro x y he
    have hxy := deleteEdges_adj.mp he.1
    have h1 : (pages G x y ∩ C).card ≤ 1 := by
      by_contra! h
      exact hxy.2 (mem_filter.mpr ⟨mem_edgeFinset.mpr hxy.1,by rw [book_pair]; omega⟩)
    exact (card_le_card (inter_subset_inter (pages_mono (repaired_le G F)) Subset.rfl)).trans h1
  have hf : (F.card : ℤ) ≤ collisions G C := by
    unfold collisions
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show F ⊆ G.edgeFinset from filter_subset ..)
      (fun e _ _ => pairs_nonneg (book G e) C))
    change (F.card : ℤ) ≤ ∑ e ∈ F, pairs (book G e) C
    rw [← mul_one (F.card : ℤ),← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro e he
    have h := (mem_filter.mp he).2
    unfold pairs
    exact one_le_mul_of_one_le_of_one_le (by omega) (by omega)
  have hd : (G.edgeFinset.card : ℤ) ≤ (H.edgeFinset.card : ℤ) + 2*r*collisions G C := by
    have h₁ : G.edgeFinset.card ≤ H.edgeFinset.card + F.card*(2*r) :=
      (exact_repair_cost hg F (filter_subset ..)).trans (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (Nat.sub_le ..)) _)
    have h₂ : (G.edgeFinset.card : ℤ) ≤ (H.edgeFinset.card : ℤ) + (F.card : ℤ)*(2*r) := by
      exact_mod_cast h₁
    linarith only [h₂,mul_le_mul_of_nonneg_left hf (show (0 : ℤ) ≤ 2*r by positivity)]
  have hw (K : SimpleGraph (Fin n)) :
      mass K C univ + mass K Cᶜ univ = 2*(K.edgeFinset.card : ℤ) := by
    rw [← mass_edges]
    exact sum_add_sum_compl C _
  have hmo : mass H Cᶜ univ ≤ mass G Cᶜ univ := mass_mono_graph (repaired_le ..) _ _
  linarith only [expand_gain hh ht hc,mass_nonneg H C C,hd,hw G,hw H,hmo]

theorem pairs_erase (P C : Finset (Fin n)) :
    (∑ x ∈ C, pairs P (C.erase x)) = ((C.card : ℤ)-2)*pairs P C := by
  have hstep (x) (hx : x ∈ C) : pairs P (C.erase x) =
      pairs P C - if x ∈ P ∩ C then 2*(((P ∩ C).card : ℤ)-1) else 0 := by
    have he : P ∩ C.erase x = (P ∩ C).erase x := by ext; simp; grind
    unfold pairs
    rw [he]
    split
    · next hu =>
      have h := card_erase_add_one hu
      have h' : (((P ∩ C).erase x).card : ℤ) + 1 = (P ∩ C).card := by exact_mod_cast h
      rw [← h']
      ring
    · next hu => rw [erase_eq_of_notMem hu,sub_zero]
  rw [sum_congr rfl hstep,sum_sub_distrib,sum_const,← sum_filter,sum_const,
    filter_mem_eq_inter,nsmul_eq_mul,nsmul_eq_mul,inter_left_comm C P C,inter_self]
  unfold pairs
  ring

theorem collisions_erase (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) :
    (∑ x ∈ C, collisions G (C.erase x)) = ((C.card : ℤ)-2)*collisions G C := by
  unfold collisions
  rw [sum_comm]
  simp_rw [pairs_erase]
  rw [mul_sum]

theorem mass_erase (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) :
    (∑ x ∈ C, mass G (C.erase x) univ) = ((C.card : ℤ)-1)*mass G C univ := by
  simp_rw [mass_degree]
  have hstep (x) (hx : x ∈ C) : ∑ y ∈ C.erase x, (G.degree y : ℤ) =
      (∑ y ∈ C, (G.degree y : ℤ)) - G.degree x :=
    eq_sub_of_add_eq (sum_erase_add _ _ hx)
  rw [sum_congr rfl hstep,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring


noncomputable def potential (G : SimpleGraph (Fin n)) (r l : ℕ) (C : Finset (Fin n)) : ℤ :=
  ((C.card : ℤ)-1)*mass G C univ - 6*r*((l : ℤ)-1)*collisions G C

theorem potential_erase (G : SimpleGraph (Fin n)) (r l : ℕ) (C : Finset (Fin n)) :
    (∑ x ∈ C, potential G r l (C.erase x)) = ((C.card : ℤ)-2)*potential G r l C := by
  have he (x) (hx : x ∈ C) : potential G r l (C.erase x) =
      ((C.card : ℤ)-2)*mass G (C.erase x) univ - 6*r*((l : ℤ)-1)*collisions G (C.erase x) := by
    have h : ((C.erase x).card : ℤ) + 1 = C.card := by exact_mod_cast card_erase_add_one hx
    unfold potential
    rw [← h]
    ring
  rw [sum_congr rfl he,sum_sub_distrib,← mul_sum,← mul_sum,mass_erase,collisions_erase]
  unfold potential
  ring

theorem select_subset (G : SimpleGraph (Fin n)) (r : ℕ) (hl : 2 ≤ l)
    (C : Finset (Fin n)) (hc : l ≤ C.card) :
    ∃ D : Finset (Fin n), D.card = l ∧
      (l : ℤ) * potential G r l C ≤
        C.card*((C.card : ℤ)-1)*(mass G D univ - 6*r*collisions G D) := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases h : C.card = l
    · refine ⟨C,h,?_⟩
      unfold potential
      rw [h]
      exact le_of_eq (by ring)
    obtain ⟨x,hx,hx'⟩ := exists_max_image C (fun y => potential G r l (C.erase y))
      (card_pos.mp (by omega))
    have ht := sum_le_card_nsmul _ _ _ hx'
    rw [potential_erase,nsmul_eq_mul] at ht
    have he : l ≤ (C.erase x).card := by rw [card_erase_of_mem hx]; omega
    obtain ⟨D,hd,hD⟩ := ih _ (erase_ssubset hx) he
    have hcard : ((C.erase x).card : ℤ) = C.card - 1 := by
      have := card_erase_add_one hx; omega
    rw [hcard] at hD
    refine ⟨D,hd,?_⟩
    apply le_of_mul_le_mul_left _ (show (0 : ℤ) < (C.card : ℤ)-2 by omega)
    linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℤ) l),
      mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℤ) C.card)]

theorem partial_growth (hl : 2 ≤ l) (hn : l ≤ n) (r : ℕ) :
    (l : ℤ)*(2*((n : ℤ)-1)-6*(r : ℤ)^3*((l : ℤ)-1))*((eFunction n r - 1 : ℕ) : ℤ) ≤
      n*((n : ℤ)-1)*(((eFunction (n+l) (r+1)-1 : ℕ) : ℤ) - ((eFunction n r - 1 : ℕ) : ℤ)) := by
  obtain ⟨G,hg,he⟩ := extremizer n r
  obtain ⟨C,hc,hC⟩ := select_subset G r hl univ (by simpa using hn)
  unfold potential at hC
  rw [mass_edges,card_univ,Fintype.card_fin] at hC
  rw [← he,Nat.add_sub_cancel]
  have hb := repair_lift hg hc
  have hu := mul_le_mul_of_nonneg_left (collisions_max hg)
    (show (0 : ℤ) ≤ l*(6*(r : ℤ)*((l : ℤ)-1)) from
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (by omega)))
  linarith only [hC,hu,mul_le_mul_of_nonneg_left hb
    (show (0 : ℤ) ≤ n*((n : ℤ)-1) from mul_nonneg (by positivity) (by omega))]


theorem scale_growth (hl : l ≤ n) (hn : 2 ≤ n) (r : ℕ) :
    (((n : ℝ)+l)^2-(1+6*(r : ℝ)^3)*(l : ℝ)^2) * count n r ≤
      (n : ℝ)^2*count (n+l) (r+1) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc : 0 ≤ count n r := by unfold count; positivity
  by_cases h : 2 ≤ l
  · have hb : (l : ℝ)*(2*((n : ℝ)-1)-6*(r : ℝ)^3*((l : ℝ)-1))*count n r ≤
        (n : ℝ)*((n : ℝ)-1)*(count (n+l) (r+1) - count n r) := by
      have h' := (Int.cast_le (R := ℝ)).mpr (partial_growth h hl r)
      push_cast at h'
      exact h'
    have h1 : 0 < (n : ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast hn)
    apply le_of_mul_le_mul_left _ h1
    have h₂ : (0 : ℝ) ≤ (n-l : ℝ) := sub_nonneg.mpr (by exact_mod_cast hl)
    linarith only [mul_le_mul_of_nonneg_left hb hn'.le,
      mul_nonneg (show (0 : ℝ) ≤ 6*(r : ℝ)^3*l*count n r by positivity) h₂]
  have hl' : l = 0 ∨ l = 1 := by omega
  rcases hl' with rfl | rfl
  · simpa using mul_le_mul_of_nonneg_left (count_mono n r)
      (show (0 : ℝ) ≤ (n : ℝ)^2 from sq_nonneg _)
  have h₁ : ((n : ℝ)+2)*count n r ≤ n*count (n+1) (r+1) := by
    unfold count; exact_mod_cast growth n r
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h₁ hn'.le,
    show (0 : ℝ) ≤ 6*(r : ℝ)^3*count n r by positivity]

noncomputable def density (n r : ℕ) := count n r / (n : ℝ)^2

theorem density_pos (hr : 2 ≤ r) (hn : 3 ≤ n) : 0 < density n r :=
  div_pos (count_pos hr hn) (by have : 0 < n := (by omega); positivity)

theorem density_small (r : ℕ) {c : ℝ} (hc : 0 < c) : ∀ᶠ n in atTop, density n r < c := by
  filter_upwards [sparse r (half_pos hc),eventually_ge_atTop 1] with n h hn
  obtain ⟨G,hg,he⟩ := extremizer n r
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold density count
  rw [← he,Nat.add_sub_cancel,div_lt_iff₀ (by positivity)]
  exact (h G hg).trans_lt (mul_lt_mul_of_pos_right (half_lt_self hc) (by positivity))

noncomputable def stepLoss (n m : ℕ) : ℝ := ((↑(m-n : ℕ) : ℝ) / m)^2

theorem density_step {m : ℕ} (hn : 3 ≤ n) (hm : n ≤ m) (hm' : m ≤ 2*n) (r : ℕ) :
    density n r * (1-(1+6*(r : ℝ)^3)*stepLoss n m) ≤ density m (r+1) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
  have hg := scale_growth (show l ≤ n by omega) (by omega) r
  unfold density stepLoss
  rw [Nat.add_sub_cancel_left,Nat.cast_add]
  have hn' : 0 < n := by omega
  field_simp
  linarith only [hg]

theorem density_progress {m : ℕ} (hn : 3 ≤ n) (hm : n ≤ m) (hm' : m ≤ 2*n) (hr : 2 ≤ r) :
    density n r * (1-((1+6*(r : ℝ)^3)*stepLoss n m+relGap m r)) ≤ density m r := by
  have h₁ := count_pos hr (hn.trans hm)
  have h₂ := count_pos (show 2 ≤ r+1 by omega) (hn.trans hm)
  have he : 1-relGap m r = count m r / count m (r+1) := by unfold relGap; field_simp; ring
  have he' : density m (r+1) * (1-relGap m r) = density m r := by
    rw [he]; unfold density; field_simp
  have hu : 0 ≤ 1-relGap m r := he.symm ▸ (div_pos h₁ h₂).le
  have hl : 0 ≤ (1+6*(r : ℝ)^3)*stepLoss n m := by unfold stepLoss; positivity
  have hh := mul_le_mul_of_nonneg_right (density_step hn hm hm' r) hu
  rw [he'] at hh
  linarith only [hh,mul_nonneg (mul_nonneg (density_pos hr hn).le hl) (relGap_nonneg m r)]

theorem nonsummable_loss {p a : ℕ → ℝ} (hp : ∀ i, 0 < p i)
    (hz : ∀ c : ℝ, 0 < c → ∀ᶠ i in atTop, p i < c)
    (ha : ∀ i, 0 ≤ a i) (hs : ∀ i, p i * (1-a i) ≤ p (i+1)) :
    ¬ Summable a := by
  intro h
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp h.hasSum.tendsto_sum_nat) (1/4) (by norm_num))
  have hi (j) (hj : N ≤ j) :
      p N * (1 - ((∑ i ∈ range j, a i) - ∑ i ∈ range N, a i)) ≤ p j := by
    induction j,hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have hsum : (∑ i ∈ range N, a i) ≤ ∑ i ∈ range j, a i :=
        sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun i _ _ => ha i)
      rw [sum_range_succ]
      by_cases hle : 0 ≤ 1-a j
      · have hb := (mul_le_mul_of_nonneg_right ih hle).trans (hs j)
        linarith only [hb,mul_nonneg (mul_nonneg (hp N).le (sub_nonneg.mpr hsum)) (ha j)]
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos (hp N).le (by linarith)) (hp _).le
  obtain ⟨j,hj,hj'⟩ := ((eventually_ge_atTop N).and (hz _ (half_pos (hp N)))).exists
  have hs₁ := hN N le_rfl
  have hs₂ := hN j hj
  simp only [Real.dist_eq,abs_lt] at hs₁ hs₂
  apply hj'.not_ge
  refine le_trans ?_ (hi j hj)
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by linarith) (hp N).le

theorem nonsummable_along (hr : 2 ≤ r) (s : ℕ → ℕ) (hin : Monotone s)
    (ht : Tendsto s atTop atTop) (h₀ : ∀ i, 3 ≤ s i)
    (hd : ∀ i, s (i+1) ≤ 2*s i)
    (hc : Summable (fun i => stepLoss (s i) (s (i+1)))) :
    ¬ Summable (fun i => relGap (s i) r) := by
  intro h
  have h' := (summable_nat_add_iff 1).2 h
  apply nonsummable_loss (p := fun i => density (s i) r)
    (fun i => density_pos hr (h₀ i)) (fun _ hx => ht.eventually (density_small r hx)) _ _
    ((hc.mul_left (1+6*(r : ℝ)^3)).add h')
  · intro i
    exact add_nonneg (by unfold stepLoss; positivity) (relGap_nonneg _ _)
  · intro i
    exact density_progress (h₀ i) (hin (Nat.le_succ i)) (hd i) hr



theorem nonsummable_mesh (hr : 2 ≤ r) (s : ℕ → ℕ) (hin : Monotone s)
    (ht : Tendsto s atTop atTop)
    (hc : Summable (fun i => stepLoss (s i) (s (i+1)))) :
    ¬ Summable (fun i => relGap (s i) r) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((ht.eventually (eventually_ge_atTop 3)).and
    (hc.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1/4 by norm_num))))
  let u := fun i => s (i+N)
  have hz (i) : 3 ≤ u i := (hN (i+N) (by omega)).1
  have hd (i) : u (i+1) ≤ 2*u i := by
    have hh := (hN (i+N) (by omega)).2
    change stepLoss (s (i+N)) (s (i+N+1)) < (1:ℝ)/4 at hh
    rw [show i+N+1=i+1+N by omega] at hh
    by_contra! h
    have h₁ : 0 < (u (i+1) : ℝ) := by exact_mod_cast (show 0 < u (i+1) by omega)
    have h₂ : (1:ℝ)/2 ≤ ((↑(u (i+1)-u i : ℕ) : ℝ) / u (i+1)) := by
      rw [le_div_iff₀ h₁,Nat.cast_sub (by omega : u i ≤ u (i+1))]
      have h' : (2:ℝ)*u i < u (i+1) := by exact_mod_cast h
      linarith
    change stepLoss (u i) (u (i+1)) < (1:ℝ)/4 at hh
    unfold stepLoss at hh
    nlinarith
  have hu : Summable (fun i => stepLoss (u i) (u (i+1))) := by
    have h := (summable_nat_add_iff N).2 hc
    simpa only [u,show ∀ i, i+1+N=i+N+1 by intro; omega] using h
  intro h
  exact nonsummable_along hr u (hin.comp (fun i j hij => Nat.add_le_add_right hij N))
    (ht.comp (tendsto_add_atTop_nat N)) hz hd hu ((summable_nat_add_iff N).2 h)

theorem power_increment (i d : ℕ) :
    ((i+1)^d - i^d)* (i+1) ≤ d * (i+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hp : i^d ≤ (i+1)^d := by gcongr; omega
    rw [Nat.sub_mul,Nat.sub_le_iff_le_add] at ih
    simp only [Nat.sub_mul,pow_succ,Nat.sub_le_iff_le_add]
    nlinarith only [Nat.mul_le_mul_right (i+1) ih,Nat.mul_le_mul_right (i+1) hp]


theorem power_cost (d : ℕ) :
    Summable (fun i : ℕ => stepLoss (i^d) ((i+1)^d)) := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
    (((summable_nat_add_iff 1).2 hs).mul_left ((d : ℝ)^2))
  intro i
  have hp : (↑((i+1)^d-i^d : ℕ) : ℝ) / ↑((i+1)^d) ≤ (d : ℝ) / ↑(i+1 : ℕ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast power_increment i d
  unfold stepLoss
  apply le_trans (pow_le_pow_left₀ (by positivity) hp 2)
  rw [div_pow,mul_one_div]

theorem nonsummable_powers (hr : 2 ≤ r) {d : ℕ} (hd : 0 < d) :
    ¬ Summable (fun i : ℕ => relGap (i^d) r) :=
  nonsummable_mesh hr (fun i => i^d) (fun _ _ h => Nat.pow_le_pow_left h _)
    (tendsto_pow_atTop hd.ne') (power_cost d)


theorem stepLoss_interlace {a b c d e : ℕ} (ha : a ≤ b) (hb : b ≤ c)
    (hc : c ≤ d) (hd : d ≤ e) (hp : 0 < c) :
    stepLoss b d ≤ 2*(stepLoss a c + stepLoss c e) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hp
  have hd' : (0 : ℝ) < d := by exact_mod_cast hp.trans_le hc
  have he' : (0 : ℝ) < e := by exact_mod_cast (hp.trans_le hc).trans_le hd
  have h₁ : ((↑(c-b : ℕ) : ℝ)/d) ≤ (↑(c-a : ℕ) : ℝ)/c := by
    gcongr
  have h₂ : ((↑(d-c : ℕ) : ℝ)/d) ≤ (↑(e-c : ℕ) : ℝ)/e := by
    rw [div_le_div_iff₀ hd' he',Nat.cast_sub hc,Nat.cast_sub (hc.trans hd)]
    nlinarith only [mul_le_mul_of_nonneg_left (show (d : ℝ) ≤ e by exact_mod_cast hd) hc'.le]
  have h₃ : (↑(d-b : ℕ) : ℝ)/d ≤ (↑(c-a : ℕ) : ℝ)/c + (↑(e-c : ℕ) : ℝ)/e := by
    rw [show d-b = c-b + (d-c) by omega,Nat.cast_add,add_div]
    exact add_le_add h₁ h₂
  unfold stepLoss
  apply le_trans (pow_le_pow_left₀ (by positivity) h₃ 2)
  nlinarith only [sq_nonneg ((↑(c-a : ℕ) : ℝ)/c - (↑(e-c : ℕ) : ℝ)/e)]

theorem nonsummable_windows (hr : 2 ≤ r) {d : ℕ} (hd : 0 < d)
    (s : ℕ → ℕ) (hs : ∀ i, i^d ≤ s i ∧ s i ≤ (i+1)^d) :
    ¬ Summable (fun i => relGap (s i) r) := by
  have hmono : Monotone s := monotone_nat_of_le_succ (fun i => (hs i).2.trans (hs (i+1)).1)
  have ht := tendsto_atTop_mono (fun i => (hs i).1) (tendsto_pow_atTop hd.ne')
  apply nonsummable_mesh hr _ hmono ht
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun i => stepLoss_interlace (hs i).1 (hs i).2 (hs (i+1)).1 (hs (i+1)).2 (by positivity))
    (((power_cost d).add ((summable_nat_add_iff 1).2 (power_cost d))).mul_left 2)

theorem power_lower (hr : 2 ≤ r) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ i : ℕ in atTop, ∀ n : ℕ, i^d ≤ n → i^(2*d-1) < eFunction n r - 1 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (almost_quadratic hr d 1)
  filter_upwards [(tendsto_pow_atTop hd.ne').eventually (eventually_ge_atTop N),
    eventually_ge_atTop 1] with i hi hi' n hn
  have h := hN n (hi.trans hn)
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  rw [one_mul,show 2*d = 2*d-1+1 by omega,pow_succ,mul_comm (n^(2*d-1))] at h
  have hu := Nat.lt_of_mul_lt_mul_left h
  by_contra! hle
  apply hu.not_ge
  calc
    _ ≤ (i^(2*d-1))^d := Nat.pow_le_pow_left hle _
    _ = (i^d)^(2*d-1) := by rw [← pow_mul,← pow_mul,mul_comm (2*d-1)]
    _ ≤ n^(2*d-1) := Nat.pow_le_pow_left hn _

theorem frequent_windows (hr : 2 ≤ r) {d : ℕ} (hd : 2 ≤ d) :
    ∃ᶠ i : ℕ in atTop, ∀ n : ℕ, i^d ≤ n → n ≤ (i+1)^d →
      eFunction n r + i^(2*d-3) < eFunction n (r+1) := by
  by_contra h
  simp only [not_frequently,not_forall,not_lt] at h
  have hp : 0 < d := by omega
  have aux (i : ℕ) : ∃ n : ℕ, i^d ≤ n ∧ n ≤ (i+1)^d ∧
      ((∃ m, i^d ≤ m ∧ m ≤ (i+1)^d ∧ eFunction m (r+1) ≤ eFunction m r + i^(2*d-3)) →
        eFunction n (r+1) ≤ eFunction n r + i^(2*d-3)) := by
    by_cases hw : ∃ m, i^d ≤ m ∧ m ≤ (i+1)^d ∧ eFunction m (r+1) ≤ eFunction m r + i^(2*d-3)
    · obtain ⟨m,hm,hm',hm''⟩ := hw
      exact ⟨m,hm,hm',fun _ => hm''⟩
    exact ⟨i^d,le_rfl,by gcongr; omega,fun he => (hw he).elim⟩
  choose s hs h₁ h₂ using aux
  apply nonsummable_windows hr hp s (fun i => ⟨hs i,h₁ i⟩)
  have hsum : Summable (fun i : ℕ => 1/(i : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  apply hsum.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h,power_lower (show 2 ≤ r+1 by omega) hp,eventually_ge_atTop 1]
    with i hi hi' hpos
  have hw : eFunction (s i) (r+1) ≤ eFunction (s i) r + i^(2*d-3) := by
    apply h₂ i
    obtain ⟨x,hx,hx',hx''⟩ := hi
    exact ⟨x,hx,hx',hx''⟩
  have hlu : (i : ℝ)^(2*d-1) < count (s i) (r+1) := by
    unfold count; exact_mod_cast hi' (s i) (hs i)
  have hgu : count (s i) (r+1) - count (s i) r ≤ (i : ℝ)^(2*d-3) := by
    rw [count_eq,count_eq]
    have hw' : (eFunction (s i) (r+1) : ℝ) ≤ eFunction (s i) r + (i : ℝ)^(2*d-3) := by
      exact_mod_cast hw
    linarith
  rw [Real.norm_of_nonneg (relGap_nonneg ..)]
  unfold relGap
  rw [div_le_div_iff₀ (lt_trans (by positivity) hlu) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right hgu (sq_nonneg _)).trans ?_
  rw [← pow_add,show 2*d-3+2=2*d-1 by omega]
  exact hlu.le

end Erdos600.Structural

/-! ## Full doubling windows at the first threshold -/

open Finset SimpleGraph Filter
open scoped Classical Topology

namespace Erdos600.Structural

variable {n m r l : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}

theorem inside_erase (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) :
    (∑ x ∈ C, mass G (C.erase x) (C.erase x)) = ((C.card : ℤ)-2)*mass G C C := by
  have he (x) (hx : x ∈ C) (A : Finset (Fin n)) :
      mass G (C.erase x) A + mass G {x} A = mass G C A := by
    unfold mass
    rw [sum_singleton]
    exact sum_erase_add _ _ hx
  have hstep (x) (hx : x ∈ C) :
      mass G (C.erase x) (C.erase x) = mass G C C - 2*mass G {x} C := by
    have h₁ := he x hx C
    have h₂ := he x hx (C.erase x)
    have h₃ := he x hx {x}
    rw [mass_swap G C (C.erase x),mass_swap G {x} (C.erase x)] at h₂
    rw [mass_swap G C {x},show mass G {x} {x} = 0 by simp [mass,entry]] at h₃
    omega
  have hsum : ∑ x ∈ C, mass G {x} C = mass G C C := by simp [mass]
  rw [sum_congr rfl hstep,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,hsum]
  ring

noncomputable def standardScore (G : SimpleGraph (Fin n)) (l : ℕ) (C : Finset (Fin n)) :=
  2*((C.card : ℤ)-1)*mass G C univ + ((l : ℤ)-1)*mass G C C

theorem standard_erase (G : SimpleGraph (Fin n)) (l : ℕ) (C : Finset (Fin n)) :
    (∑ x ∈ C, standardScore G l (C.erase x)) = ((C.card : ℤ)-2)*standardScore G l C := by
  have he (x) (hx : x ∈ C) : standardScore G l (C.erase x) =
      2*((C.card : ℤ)-2)*mass G (C.erase x) univ + ((l : ℤ)-1)*mass G (C.erase x) (C.erase x) := by
    have h : ((C.erase x).card : ℤ) + 1 = C.card := by exact_mod_cast card_erase_add_one hx
    unfold standardScore
    rw [← h]
    ring
  rw [sum_congr rfl he,sum_add_distrib,← mul_sum,← mul_sum,mass_erase,inside_erase]
  unfold standardScore
  ring

theorem standard_subset (G : SimpleGraph (Fin n)) (hl : 2 ≤ l)
    (C : Finset (Fin n)) (hc : l ≤ C.card) :
    ∃ D : Finset (Fin n), D.card = l ∧
      (l : ℤ) * standardScore G l C ≤
        C.card*((C.card : ℤ)-1)*(2*mass G D univ + mass G D D) := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases h : C.card = l
    · refine ⟨C,h,?_⟩
      unfold standardScore
      rw [h]
      exact le_of_eq (by ring)
    obtain ⟨x,hx,hx'⟩ := exists_max_image C (fun y => standardScore G l (C.erase y))
      (card_pos.mp (by omega))
    have ht := sum_le_card_nsmul _ _ _ hx'
    rw [standard_erase,nsmul_eq_mul] at ht
    have he : l ≤ (C.erase x).card := by rw [card_erase_of_mem hx]; omega
    obtain ⟨D,hd,hD⟩ := ih _ (erase_ssubset hx) he
    have hcard : ((C.erase x).card : ℤ) = C.card - 1 := by
      have := card_erase_add_one hx; omega
    rw [hcard] at hD
    refine ⟨D,hd,?_⟩
    apply le_of_mul_le_mul_left _ (show (0 : ℤ) < (C.card : ℤ)-2 by omega)
    linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℤ) l),
      mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℤ) C.card)]

theorem full_step (hn : 3 ≤ n) (hm : n ≤ m) (hm' : m ≤ 2*n) : dens n 2 ≤ dens m 3 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
  by_cases hl : l < 2
  · rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
    · exact div_le_div_of_nonneg_right (count_mono n 2) (by positivity)
    exact dens_step _ (by omega)
  obtain ⟨G,hg,he⟩ := extremizer n 2
  obtain ⟨C,hc,hC⟩ := standard_subset G (le_of_not_gt hl) univ
    (by rw [card_univ,Fintype.card_fin]; omega)
  unfold standardScore at hC
  rw [mass_edges,card_univ,Fintype.card_fin] at hC
  have hb := expand_gain hg (thin_two hg C) hc
  have h₁ : (0 : ℤ) ≤ n*((n : ℤ)-1) := mul_nonneg (by positivity) (by omega)
  have ha : ((n : ℤ)+l)*((n : ℤ)+l+1)*G.edgeFinset.card ≤
      (n : ℤ)*(n+1)*((eFunction (n+l) 3 - 1 : ℕ) : ℤ) := by
    apply le_of_mul_le_mul_left _ (show (0 : ℤ) < (n : ℤ)-1 by omega)
    have h₂ : (0 : ℤ) ≤ l*((l : ℤ)-1)*G.edgeFinset.card :=
      mul_nonneg (mul_nonneg (by positivity) (by omega)) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hC (show (0 : ℤ) ≤ n+1 by positivity),
      mul_le_mul_of_nonneg_left hb
        (mul_nonneg h₁ (show (0 : ℤ) ≤ n+1 by positivity)),h₂]
  have hpos : 0 < n := by omega
  unfold dens count
  rw [← he,Nat.add_sub_cancel,div_le_div_iff₀ (by positivity) (by positivity),mul_comm,mul_comm
    (↑(eFunction (n+l) 3 - 1 : ℕ) : ℝ),Nat.cast_add]
  have ha' := (Int.cast_le (R := ℝ)).mpr ha
  push_cast at ha'
  exact ha'

theorem double_progress (hn : 3 ≤ n) (hm : n ≤ m) (hm' : m ≤ 2*n) :
    dens n 2 * (1-relGap m 2) ≤ dens m 2 := by
  have hp := count_pos (le_refl 2) (hn.trans hm)
  have hq := count_pos (by decide : 2 ≤ 3) (hn.trans hm)
  have he : 1-relGap m 2 = count m 2 / count m 3 := by
    unfold relGap; norm_num; field_simp; ring
  rw [he]
  refine (mul_le_mul_of_nonneg_right (full_step hn hm hm') (div_pos hp hq).le).trans_eq ?_
  unfold dens
  field_simp


open Real in
theorem log_cost (f : ℕ → ℕ) {c : ℝ} (hc : 0 < c)
    (hf : ∀ i, 2^(i+1) ≤ f i) (h : ∀ i, relGap (f i) 2 ≤ c / (log (f i))^2) :
    Summable (fun i => relGap (f i) 2) := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  refine Summable.of_nonneg_of_le (fun _ => relGap_nonneg ..) ?_
    (((summable_nat_add_iff 1).2 hs).mul_left (c / log 2 ^ 2))
  intro i
  have hp := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have he := log_le_log (show (0 : ℝ) < 2^(i+1) by positivity)
    (show (2 : ℝ)^(i+1) ≤ f i by exact_mod_cast hf i)
  rw [log_pow] at he
  refine (h i).trans ?_
  calc
    _ ≤ c / (↑(i+1 : ℕ) * log 2)^2 :=
      div_le_div_of_nonneg_left hc.le (by positivity)
        (pow_le_pow_left₀ (by positivity) he 2)
    _ = _ := by rw [mul_pow]; ring

open Real in
theorem frequent_doubling {c : ℝ} (hc : 0 < c) :
    ∃ᶠ n : ℕ in atTop, ∀ m : ℕ, n < m → m ≤ 2*n →
      c / (log m)^2 < relGap m 2 := by
  by_contra h
  simp only [not_frequently,not_forall,not_lt] at h
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let low := fun m : ℕ => relGap m 2 ≤ c / (log m)^2
  have aux (n : ℕ) : ∃ t : ℕ, N ≤ n →
      n < t ∧ t ≤ 2*n ∧ low t ∧ ∀ z, n < z → z ≤ 2*n → low z → z ≤ t := by
    by_cases hn : N ≤ n
    · obtain ⟨m,hm,hm',hm''⟩ := hN n hn
      let S := (Ioc n (2*n)).filter low
      have hne : S.Nonempty := ⟨m,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hm,hm'⟩,hm''⟩⟩
      obtain ⟨t,ht,ht'⟩ := exists_max_image S id hne
      obtain ⟨he,hlo⟩ := mem_filter.mp ht
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp he
      exact ⟨t,fun _ => ⟨h₁,h₂,hlo,fun z hz hz' hl =>
        ht' z (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hz,hz'⟩,hl⟩)⟩⟩
    exact ⟨0,fun h => (hn h).elim⟩
  choose b hb using aux
  let s : ℕ → ℕ := fun i => (fun a => b (b a))^[i] (N+3)
  have he (i) : s (i+1) = b (b (s i)) := Function.iterate_succ_apply' _ _ _
  have hg (j) (hj : N ≤ j) : 2*j < b (b j) := by
    obtain ⟨ha,_,_,hm⟩ := hb j hj
    obtain ⟨ha',_,hc',_⟩ := hb (b j) (by omega)
    exact lt_of_not_ge (fun h => ha'.not_ge (hm _ (by omega) h hc'))
  have hlo (i : ℕ) : N+3 ≤ s i ∧ 2^(i+1) ≤ s i := by
    induction i with
    | zero => change N+3 ≤ N+3 ∧ 2^1 ≤ N+3; omega
    | succ i ih =>
      rw [he,pow_succ _ (i+1)]
      have := hg (s i) (by omega)
      omega
  have h₁ (i) := hb (s i) (by have := hlo i; omega)
  have h₂ (i) := hb (b (s i)) (by have := hlo i; have := (h₁ i).1; omega)
  have hs : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun i => (hlo i).2)
      ((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)).comp (tendsto_add_atTop_nat 1))
  have hs₁ := log_cost (fun i => b (s i)) hc
    (fun i => (hlo i).2.trans (h₁ i).1.le) (fun i => (h₁ i).2.2.1)
  have hs₂ := log_cost (fun i => b (b (s i))) hc
    (fun i => (hlo i).2.trans ((h₁ i).1.trans (h₂ i).1).le) (fun i => (h₂ i).2.2.1)
  have h3 (i) : 3 ≤ s i := by have := hlo i; omega
  apply nonsummable_loss (p := fun i => dens (s i) 2)
    (fun i => dens_pos (le_refl _) (h3 i)) (fun _ hx => hs.eventually (dens_small 2 hx))
    (fun i => add_nonneg (relGap_nonneg ..) (relGap_nonneg ..)) _ (hs₁.add hs₂)
  intro i
  rw [he]
  have hstep := double_progress (h3 i) (h₁ i).1.le (h₁ i).2.1
  have hstep' := double_progress ((h3 i).trans (h₁ i).1.le) (h₂ i).1.le (h₂ i).2.1
  have hpos := count_pos (le_refl 2) ((h3 i).trans ((h₁ i).1.trans (h₂ i).1).le)
  have hu : 0 ≤ 1 - relGap (b (b (s i))) 2 := by
    have hp := hpos.trans_le (count_mono _ 2)
    exact sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  have hd := (mul_le_mul_of_nonneg_right hstep hu).trans hstep'
  linarith only [hd,mul_nonneg (mul_nonneg (dens_pos (le_refl 2) (h3 i)).le
    (relGap_nonneg (b (s i)) 2)) (relGap_nonneg (b (b (s i))) 2)]


open Real in
theorem explicit_lower (hr : 2 ≤ r) (hn : 6 ≤ n) :
    (n : ℝ)^2 * exp (-4*√(log n)) / 48 ≤ count n r := by
  let m := n / 6
  have hm : 0 < m := by unfold m; omega
  have h₁ : (n : ℝ) ≤ 12*m := by exact_mod_cast (show n ≤ 12*m by unfold m; omega)
  have h₂ : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by unfold m; omega)
  have h₃ : 3*(m : ℝ)*rothNumberNat m ≤ count n r := by
    have h := (roth_lower m (show 6*m ≤ n by unfold m; omega)).trans_le
      (threshold_mono hr)
    unfold count
    exact_mod_cast (show 3*m*rothNumberNat m ≤ eFunction n r - 1 by omega)
  calc
    _ ≤ (12*(m : ℝ))^2 * exp (-4*√(log m)) / 48 := by
      have hh := sqrt_le_sqrt (log_le_log (by positivity) h₂)
      exact div_le_div_of_nonneg_right (mul_le_mul
        (pow_le_pow_left₀ (by positivity) h₁ 2) (exp_le_exp.mpr (by linarith))
        (by positivity) (by positivity)) (by norm_num)
    _ = 3*m*((m : ℝ)*exp (-4*√(log m))) := by ring
    _ ≤ 3*(m : ℝ)*rothNumberNat m := by gcongr; exact Behrend.roth_lower_bound
    _ ≤ _ := h₃

open Real in
theorem doubling_lower {c : ℝ} (hc : 0 < c) :
    ∃ᶠ n : ℕ in atTop, ∀ m : ℕ, n < m → m ≤ 2*n →
      c * (m : ℝ)^2 * exp (-4*√(log m)) / (log m)^2 <
        (eFunction m 3 : ℝ) - eFunction m 2 := by
  apply ((frequent_doubling (show 0 < 48*c by positivity)).and_eventually
    (eventually_ge_atTop 6)).mono
  rintro n ⟨h,hn⟩ m hm hm'
  have hg := h m hm hm'
  have hu := explicit_lower (show 2 ≤ 3 by decide) (show 6 ≤ m by omega)
  have hp := count_pos (show 2 ≤ 3 by decide) (show 3 ≤ m by omega)
  have hl : 0 < log m := log_pos (by exact_mod_cast (show 1 < m by omega))
  unfold relGap at hg
  norm_num at hg
  rw [lt_div_iff₀ hp,count_eq,count_eq] at hg
  rw [count_eq] at hu
  have hz := mul_le_mul_of_nonneg_left hu (show 0 ≤ 48*c/(log m)^2 by positivity)
  have hb := hz.trans_lt hg
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [hb]

end Erdos600.Structural

/-! ## Long intervals at arbitrary fixed thresholds -/

open Filter Real
open scoped Classical Topology

namespace Erdos600.Structural

variable {n m r : ℕ}

theorem finite_escape (p : ℕ → ℝ) (N : ℕ) (hp : 0 < p N)
    (hz : ∀ c : ℝ, 0 < c → ∀ᶠ i in atTop, p i < c)
    (hs : ∀ i ≥ N, ∃ j > i, p i ≤ p j) : False := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hz _ hp)
  have he (k : ℕ) : ∃ i ≥ N+k, p N ≤ p i := by
    induction k with
    | zero => exact ⟨N,le_rfl,le_rfl⟩
    | succ k ih =>
      obtain ⟨i,hi,hpi⟩ := ih
      obtain ⟨j,hj,hpj⟩ := hs i (by omega)
      exact ⟨j,by omega,hpi.trans hpj⟩
  obtain ⟨i,hi,hpi⟩ := he K
  exact hpi.not_gt (hK i (by omega))

theorem log_step {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2*a) (hl : 2 ≤ log a)
    (hx : a/(log a)^2 ≤ b-a) (hy : b-a ≤ 3*a/(log a)^2) :
    ((b-a)/b)^2 ≤ 9/(log a)^4 ∧ 1/(4*(log a)^4) ≤ 1/log a - 1/log b := by
  have hb' := ha.trans_le hab
  have hl' : 0 < log a := by linarith
  have hh := log_le_log ha hab
  have hm := hl'.trans_le hh
  have hlow : 1/(2*(log a)^2) ≤ (b-a)/b := by
    rw [div_le_div_iff₀ (by positivity) hb']
    rw [div_le_iff₀ (by positivity)] at hx
    linarith only [hx,hb]
  have hhi : (b-a)/b ≤ 3/(log a)^2 := by
    rw [div_le_div_iff₀ hb' (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hy
    linarith only [hy,hab]
  constructor
  · refine (pow_le_pow_left₀ (by have := sub_nonneg.mpr hab; positivity) hhi 2).trans_eq ?_
    rw [div_pow]; ring
  have hlog : (b-a)/b ≤ log b-log a := by
    have := one_sub_inv_le_log_of_pos (div_pos hb' ha)
    rw [log_div hb'.ne' ha.ne',inv_div] at this
    rwa [sub_div,div_self hb'.ne']
  have hu : log b ≤ 2*log a := by
    have ht := log_le_log hb' hb
    rw [log_mul (by norm_num) ha.ne'] at ht
    linarith only [ht,hl,log_le_self (show (0 : ℝ) ≤ 2 by norm_num)]
  have he := hlow.trans hlog
  rw [div_le_iff₀ (by positivity)] at he
  rw [div_sub_div _ _ hl'.ne' hm.ne',div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (log a)),
    mul_le_mul_of_nonneg_right hu hl'.le]

theorem log_step_window {a x b : ℝ} (ha : 0 < a) (hl : 2 ≤ log a)
    (hx : a ≤ x) (hx' : x ≤ a+a/(log a)^2)
    (hb : a+a/(log a)^2 < b) (hb' : b ≤ x+x/(log x)^2) :
    b ≤ 2*a ∧ ((b-a)/b)^2 ≤ 9/(log a)^4 ∧ 1/(4*(log a)^4) ≤ 1/log a - 1/log b := by
  have hlo : 0 < log a := by linarith
  have hq : a/(log a)^2 ≤ a/4 :=
    div_le_div_of_nonneg_left ha.le (by norm_num) (by nlinarith)
  have hh : x/(log x)^2 ≤ (2*a)/(log a)^2 := by
    have hx'' : x ≤ 2*a := by linarith
    have := log_le_log ha hx
    gcongr
  have hy : b-a ≤ 3*a/(log a)^2 := by
    simp only [div_eq_mul_inv] at hx' hb' hh ⊢
    linarith only [hx',hb',hh]
  have hu : b ≤ 2*a := by
    simp only [div_eq_mul_inv] at hy hq
    linarith only [ha,hq,hy]
  have hb'' : a ≤ b := by linarith [show 0 ≤ a/(log a)^2 by positivity]
  exact ⟨hu,log_step ha hb'' hu hl (by linarith) hy⟩


theorem price_compare {p q a b k : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (hab : a ≤ b)
    (hk : k ≤ a) (hk' : 0 ≤ k) {z : ℝ} (hz : 0 ≤ z)
    (hc : z ≤ k * (1/a - 1/b)) (hg : p * (1-z) ≤ q) :
    p * (1-k/a) ≤ q * (1-k/b) := by
  have hb := ha.trans_le hab
  have ht : 0 ≤ 1 - k/b := sub_nonneg.mpr ((div_le_iff₀ hb).mpr (by linarith))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hg ht)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp
  have hx := mul_nonneg hz (div_nonneg hk' hb.le)
  simp only [div_eq_mul_inv] at hx hc ⊢
  linarith only [hx,hc]

theorem frequent_log_windows (hr : 2 ≤ r) {c : ℝ} (hc : 0 < c) :
    ∃ᶠ n : ℕ in atTop, ∀ m : ℕ, n < m → (m : ℝ) ≤ n+n/(log n)^2 →
      c / (log m)^4 < relGap m r := by
  by_contra h
  simp only [not_frequently,not_forall,not_lt] at h
  let A : ℝ := 1+6*(r : ℝ)^3
  let K := 4*(9*A+c)
  have ha : 0 < A := by unfold A; positivity
  have hk : 0 < K := by unfold K; positivity
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (h.and ((eventually_ge_atTop 3).and (ht.eventually (eventually_gt_atTop (2+K)))))
  have hL (i) (hi : N ≤ i) : 2+K < log i := (hN i hi).2.2
  let p := fun i : ℕ => density i r * (1-K/log i)
  apply finite_escape p N
  · have hl := hL N le_rfl
    exact mul_pos (density_pos hr (hN N le_rfl).2.1)
      (sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < log N)).mpr (by linarith)))
  · intro ε hε
    filter_upwards [density_small r hε,eventually_ge_atTop N] with i hi hi'
    refine lt_of_le_of_lt ?_ hi
    have hh := hL i hi'
    exact mul_le_of_le_one_right (density_pos hr (hN i hi').2.1).le
      (sub_le_self _ (div_nonneg hk.le (by linarith)))
  intro i hi
  have hi₀ := (hN i hi).2.1
  have hi' : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hli := hL i hi
  let x := ⌊(i : ℝ)+i/(log i)^2⌋₊
  have hx : i ≤ x := Nat.le_floor (by exact le_add_of_nonneg_right (by positivity))
  obtain ⟨j,hj,hj',hgap⟩ := (hN x (hi.trans hx)).1
  have hji := hx.trans hj.le
  have hs := log_step_window hi' (by linarith)
    (show (i : ℝ) ≤ x by exact_mod_cast hx)
    (show (x : ℝ) ≤ i+i/(log i)^2 from Nat.floor_le (by positivity))
    (Nat.lt_of_floor_lt hj) hj'
  obtain ⟨h₂,h₃,h₄⟩ := hs
  have h2 : j ≤ 2*i := by exact_mod_cast h₂
  have h3 : stepLoss i j ≤ 9 / (log i)^4 := by
    unfold stepLoss
    rw [Nat.cast_sub hji]
    exact h₃
  have h4 : relGap j r ≤ c / (log i)^4 := by
    have hlog := log_le_log hi' (by exact_mod_cast hji : (i : ℝ) ≤ j)
    exact hgap.trans (div_le_div_of_nonneg_left hc.le (by have : 0 < log i := (by linarith); positivity)
      (pow_le_pow_left₀ (by linarith) hlog 4))
  refine ⟨j,hx.trans_lt hj,?_⟩
  apply price_compare (density_pos hr hi₀).le (by linarith)
    (log_le_log hi' (by exact_mod_cast hji)) (by linarith) hk.le _
    _ (density_progress hi₀ hji h2 hr)
  · exact add_nonneg (by unfold stepLoss; positivity) (relGap_nonneg ..)
  · change A * stepLoss i j + relGap j r ≤ K * _
    refine (add_le_add (mul_le_mul_of_nonneg_left h3 ha.le) h4).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left h₄ hk.le)
    unfold K
    exact le_of_eq (by ring)


theorem log_windows_lower (hr : 2 ≤ r) {c : ℝ} (hc : 0 < c) :
    ∃ᶠ n : ℕ in atTop, ∀ m : ℕ, n < m → (m : ℝ) ≤ n+n/(log n)^2 →
      c * (m : ℝ)^2 * exp (-4*√(log m)) / (log m)^4 <
        (eFunction m (r+1) : ℝ) - eFunction m r := by
  apply ((frequent_log_windows hr (show 0 < 48*c by positivity)).and_eventually
    (eventually_ge_atTop 6)).mono
  rintro n ⟨h,hn⟩ m hm hm'
  have hg := h m hm hm'
  have hu := explicit_lower (show 2 ≤ r+1 by omega) (show 6 ≤ m by omega)
  have hp := count_pos (show 2 ≤ r+1 by omega) (show 3 ≤ m by omega)
  have hl : 0 < log m := log_pos (by exact_mod_cast (show 1 < m by omega))
  unfold relGap at hg
  rw [lt_div_iff₀ hp,count_eq,count_eq] at hg
  rw [count_eq] at hu
  have hb := (mul_le_mul_of_nonneg_left hu (show 0 ≤ 48*c/(log m)^4 by positivity)).trans_lt hg
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [hb]

end Erdos600.Structural

/-! ## Spoke surgery in direct powers with one page per edge -/

open Finset SimpleGraph
open scoped Classical

namespace Erdos600.Structural

variable {b n k : ℕ} {B : SimpleGraph (Fin b)} {G : SimpleGraph (Fin n)}
variable {x y z : Fin b}

theorem unique_page (hg : Admissible B 2) {a b c d} (hab : B.Adj a b)
    (hac : B.Adj a c) (hbc : B.Adj b c) (had : B.Adj a d) (hbd : B.Adj b d) : c = d :=
  card_le_one.mp (Nat.le_of_lt_succ (hg hab).2) c (mem_pages.mpr ⟨hac,hbc⟩)
    d (mem_pages.mpr ⟨had,hbd⟩)

theorem base_mates (hg : Admissible B 2) (hxy : x ≠ y) (hn : ¬ B.Adj x y)
    (A : Finset (Fin b)) (ha : A ⊆ pages B x y) :
    ∃ p : A → Fin b, Function.Injective p ∧ ∀ a : A,
      B.Adj x (p a) ∧ B.Adj a.val (p a) ∧ ¬ B.Adj y (p a) ∧ p a ≠ y := by
  have he (a : A) := (hg (mem_pages.mp (ha a.property)).1).1
  choose p hp using he
  refine ⟨p,?_,?_⟩
  · intro a a' hh
    obtain ⟨hx,_⟩ := mem_pages.mp (ha a.property)
    obtain ⟨hx',_⟩ := mem_pages.mp (ha a'.property)
    have h₁ := (mem_pages.mp (hp a)).2
    rw [hh] at h₁
    exact Subtype.ext (unique_page hg (mem_pages.mp (hp a')).1 hx h₁.symm hx'
      (mem_pages.mp (hp a')).2.symm)
  intro a
  obtain ⟨hx,hy⟩ := mem_pages.mp (ha a.property)
  obtain ⟨hu,hv⟩ := mem_pages.mp (hp a)
  refine ⟨hu,hv,fun h => hxy (unique_page hg hv hx.symm hu.symm hy.symm h.symm),?_⟩
  intro h
  exact hn (h ▸ hu)


abbrev Words (b k : ℕ) := Fin (k+1) → Fin b

def IsPower (B : SimpleGraph (Fin b)) (G : SimpleGraph (Fin n)) (e : Fin n ≃ Words b k) : Prop :=
  ∀ a c, G.Adj a c ↔ ∀ i, B.Adj (e a i) (e c i)

theorem power_admissible (hb : Admissible B 2) {e : Fin n ≃ Words b k}
    (h : IsPower B G e) : Admissible G 2 := by
  intro a c hac
  have he (i) := (hb ((h a c).mp hac i)).1
  choose w hw using he
  refine ⟨⟨e.symm w,mem_pages.mpr ?_⟩, Nat.lt_succ_iff.mpr (card_le_one.mpr ?_)⟩
  · rw [h,h,Equiv.apply_symm_apply]
    exact ⟨fun i => (mem_pages.mp (hw i)).1,fun i => (mem_pages.mp (hw i)).2⟩
  intro u hu v hv
  obtain ⟨hau,hcu⟩ := mem_pages.mp hu
  obtain ⟨hav,hcv⟩ := mem_pages.mp hv
  apply e.injective
  funext i
  exact unique_page hb ((h _ _).mp hac i) ((h _ _).mp hau i) ((h _ _).mp hcu i)
    ((h _ _).mp hav i) ((h _ _).mp hcv i)

abbrev LeafIndex (k : ℕ) (A : Finset (Fin b)) := Fin (k+1) × (Fin k → A)

variable {A : Finset (Fin b)} {e : Fin n ≃ Words b k} {p : A → Fin b}

noncomputable def axisWord (e : Fin n ≃ Words b k) (p : A → Fin b)
    (y : Fin b) (u : LeafIndex k A) : Fin n :=
  e.symm (u.1.insertNth (α := fun _ => Fin b) y (fun j => p (u.2 j)))

theorem axis_main (e : Fin n ≃ Words b k) (p : A → Fin b)
    (y : Fin b) (u : LeafIndex k A) : e (axisWord e p y u) u.1 = y := by
  simp [axisWord]

theorem axis_other (e : Fin n ≃ Words b k) (p : A → Fin b)
    (y : Fin b) (u : LeafIndex k A) (j : Fin k) :
    e (axisWord e p y u) (u.1.succAbove j) = p (u.2 j) := by
  simp [axisWord]

theorem axis_injective (e : Fin n ≃ Words b k) (hp : Function.Injective p)
    (hpy : ∀ a, p a ≠ y) : Function.Injective (axisWord e p y) := by
  intro u v he
  have hi : u.1 = v.1 := by
    by_contra hn
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hn
    have hu := axis_main e p y u
    rw [he,← hj,axis_other] at hu
    exact hpy _ hu
  apply Prod.ext hi
  funext j
  apply hp
  rw [← axis_other e p y u j,← axis_other e p y v j,he,hi]

noncomputable def cube (e : Fin n ≃ Words b k) (A : Finset (Fin b)) :=
  univ.filter (fun v => ∀ i, e v i ∈ A)

theorem cube_bound (e : Fin n ≃ Words b k) (A : Finset (Fin b)) :
    (cube e A).card ≤ A.card^(k+1) := by
  let f := fun v : (Fin (k+1) → A) => e.symm (fun i => (v i).val)
  have he : cube e A ⊆ univ.image f := by
    intro v hv
    let w : Fin (k+1) → A := fun i => ⟨e v i,(mem_filter.mp hv).2 i⟩
    exact mem_image.mpr ⟨w,mem_univ _,e.symm_apply_apply v⟩
  exact (card_le_card he).trans (card_image_le.trans (by simp))

theorem opposite_independent (hb : Admissible B 2) (hxy : x ≠ y)
    {u v} (hu : u ∈ pages B x y) (hv : v ∈ pages B x y) : ¬ B.Adj u v := by
  obtain ⟨hu₁,hu₂⟩ := mem_pages.mp hu
  obtain ⟨hv₁,hv₂⟩ := mem_pages.mp hv
  exact fun h => hxy (unique_page hb h hu₁.symm hv₁.symm hu₂.symm hv₂.symm)

noncomputable def centerWord (e : Fin n ≃ Words b k) (x : Fin b) := e.symm (fun _ => x)

theorem axis_tips (hb : Admissible B 2) (h : IsPower B G e)
    (ha : A ⊆ pages B x y) (hp : ∀ a : A, B.Adj x (p a) ∧ B.Adj a.val (p a))
    (u : LeafIndex k A) (v : Fin n) :
    v ∈ pages G (centerWord e x) (axisWord e p y u) ↔
      e v u.1 ∈ pages B x y ∧ ∀ j, e v (u.1.succAbove j) = (u.2 j).val := by
  simp only [mem_pages,h _ _,centerWord,Equiv.apply_symm_apply]
  constructor
  · rintro ⟨h₁,h₂⟩
    have hy := h₂ u.1
    rw [axis_main] at hy
    refine ⟨⟨h₁ _,hy⟩,?_⟩
    intro j
    have hy' := h₂ (u.1.succAbove j)
    rw [axis_other] at hy'
    exact unique_page hb (hp (u.2 j)).1 (h₁ _) hy'
      (mem_pages.mp (ha (u.2 j).property)).1 (hp _).2.symm
  rintro ⟨⟨hx,hy⟩,hu⟩
  constructor
  · intro i
    by_cases hi : i = u.1
    · exact hi.symm ▸ hx
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
    rw [hu]
    exact (mem_pages.mp (ha (u.2 j).property)).1
  intro i
  by_cases hi : i = u.1
  · rw [hi,axis_main]; exact hy
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
  rw [hu,axis_other]
  exact (hp _).2.symm


theorem in_cube_off_axis (u : LeafIndex k A) {v : Fin n}
    (ho : ∀ j, e v (u.1.succAbove j) = (u.2 j).val) (hv : v ∉ cube e A) :
    e v u.1 ∉ A := by
  intro hi
  apply hv
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i
  by_cases hn : i = u.1
  · rwa [hn]
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hn
  rw [ho]
  exact (u.2 j).property

theorem tensor_gain (hb : Admissible B 2) (h : IsPower B G e)
    (hxy : x ≠ y) (hn : ¬ B.Adj x y)
    (ha : A ⊆ pages B x y) (hz : (pages B x y \ A).Nonempty)
    (hsmall : (pages B x y \ A).card ≤ 2) :
    G.edgeFinset.card + (k+1)*A.card^k <
      eFunction n 3 + A.card^(k+1)*3 := by
  obtain ⟨p,hpin,hp⟩ := base_mates hb hxy hn A ha
  have hpx (a : A) := (hp a).1
  have hp' (a : A) : B.Adj x (p a) ∧ B.Adj a.val (p a) := ⟨hpx a,(hp a).2.1⟩
  let C := cube e A
  let w := centerWord e x
  let f := axisWord e p y
  let Y := univ.image f
  have hy : Y.card = (k+1)*A.card^k := by
    have hi : Function.Injective f := axis_injective e hpin (fun a => (hp a).2.2.2)
    simp [Y,card_image_of_injective _ hi,LeafIndex]
  have hc : C ⊆ G.neighborFinset w := by
    intro v hv
    rw [mem_neighborFinset,h]
    intro i
    simpa [w,centerWord] using (mem_pages.mp (ha ((mem_filter.mp hv).2 i))).1
  have hleaf : ∀ a ∈ Y, w ≠ a ∧ ¬ G.Adj w a := by
    intro a ha'
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha'
    have h₁ : e w u.1 = x := by simp [w,centerWord]
    have h₂ : e (f u) u.1 = y := axis_main e p y u
    constructor
    · intro he
      rw [he,h₂] at h₁
      exact hxy h₁.symm
    intro he
    have := (h _ _).mp he u.1
    apply hn
    rwa [h₁,h₂] at this
  have hi : ∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b := by
    intro a ha' b hb' he
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha'
    obtain ⟨v,_,rfl⟩ := mem_image.mp hb'
    have hh := (h _ _).mp he u.1
    unfold f at hh
    rw [axis_main] at hh
    by_cases huv : u.1 = v.1
    · rw [huv,axis_main] at hh
      exact hh.ne rfl
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq huv
    rw [← hj,axis_other] at hh
    exact (hp _).2.2.1 hh
  have htip (u : LeafIndex k A) (v) : v ∈ pages G w (f u) ↔
      e v u.1 ∈ pages B x y ∧ ∀ j, e v (u.1.succAbove j) = (u.2 j).val :=
    axis_tips hb h ha hp' u v
  have hl : ∀ a ∈ Y, (pages G w a \ rim G w C).Nonempty ∧ (pages G w a \ C).card ≤ 2 := by
    intro a ha'
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha'
    constructor
    · obtain ⟨z,hz⟩ := hz
      obtain ⟨hz,hza⟩ := mem_sdiff.mp hz
      let v := axisWord e (fun a : A => a.val) z u
      have hv : e v u.1 = z := axis_main _ _ _ _
      refine ⟨v,mem_sdiff.mpr ⟨(htip u _).mpr ⟨hv.symm ▸ hz,fun j => axis_other _ _ _ _ j⟩,?_⟩⟩
      intro hx
      rcases mem_union.mp hx with hx | hx
      · have := (mem_filter.mp hx).2 u.1
        exact hza (hv ▸ this)
      obtain ⟨t,ht,ht'⟩ := mem_biUnion.mp hx
      have had := (h _ _).mp (mem_pages.mp ht').2 u.1
      rw [hv] at had
      exact opposite_independent hb hxy (ha ((mem_filter.mp ht).2 u.1)) hz had
    refine le_trans (card_le_card_of_injOn (fun v => e v u.1) ?_ ?_) hsmall
    · intro v hv
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hv
      obtain ⟨h₃,h₄⟩ := (htip u v).mp h₁
      exact mem_sdiff.mpr ⟨h₃,in_cube_off_axis u h₄ h₂⟩
    intro v hv t ht he
    obtain ⟨_,hv'⟩ := (htip u v).mp (mem_sdiff.mp hv).1
    obtain ⟨_,ht'⟩ := (htip u t).mp (mem_sdiff.mp ht).1
    apply e.injective
    funext i
    by_cases hi : i = u.1
    · rw [hi]; exact he
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
    rw [hv',ht']
  have hdis : ∀ a ∈ Y, ∀ b ∈ Y, ∀ t ∈ pages G w a \ C, t ∈ pages G w b → a = b := by
    intro a ha' b hb' t ht ht'
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha'
    obtain ⟨v,_,rfl⟩ := mem_image.mp hb'
    obtain ⟨ht,hc'⟩ := mem_sdiff.mp ht
    obtain ⟨_,hu⟩ := (htip u t).mp ht
    obtain ⟨_,hv⟩ := (htip v t).mp ht'
    have he : u.1 = v.1 := by
      by_contra hn
      obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hn
      apply in_cube_off_axis u hu hc'
      rw [← hj,hv]
      exact (v.2 j).property
    apply congrArg f
    apply Prod.ext he
    funext j
    apply Subtype.ext
    rw [← hu,← hv,he]
  have hgain := shared_core_gain (power_admissible hb h) hc hleaf hi hl hdis
  rw [hy] at hgain
  exact lt_of_lt_of_le hgain (Nat.add_le_add_left (Nat.mul_le_mul_right _ (cube_bound e A)) _)



theorem power_gap (hb : Admissible B 2) (h : IsPower B G e)
    (he : G.edgeFinset.card+1 = eFunction n 2)
    (hxy : x ≠ y) (hn : ¬ B.Adj x y)
    (ha : A ⊆ pages B x y)
    (hz : (pages B x y \ A).Nonempty) (hsmall : (pages B x y \ A).card ≤ 2)
    (t : ℕ) (hk : 3*A.card + t ≤ k+1) :
    eFunction n 2 + t*A.card^k ≤ eFunction n 3 := by
  have hh := tensor_gain hb h hxy hn ha hz hsmall
  have h₁ := Nat.mul_le_mul_right (A.card^k) hk
  rw [pow_succ] at hh
  linarith

theorem power_spike (hb : Admissible B 2) (h : IsPower B G e)
    (he : G.edgeFinset.card+1 = eFunction n 2)
    (hxy : x ≠ y) (hn : ¬ B.Adj x y)
    (hsize : 3 ≤ (pages B x y).card)
    (t : ℕ) (hk : 3*((pages B x y).card-2)+t ≤ k+1) :
    eFunction n 2 + t ≤ eFunction n 3 := by
  obtain ⟨A,ha,hA⟩ := exists_subset_card_eq
    (show (pages B x y).card-2 ≤ (pages B x y).card by omega)
  have hc := card_sdiff_add_card_eq_card ha
  have ht := power_gap hb h he hxy hn ha (card_pos.mp (by omega)) (by omega)
    t (by omega)
  have hp : 0 < A.card^k := pow_pos (by omega) _
  exact (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hp) _).trans ht

end Erdos600.Structural

/-! ## A charge for each sole witness and an unconditional degree comparison -/

open Finset SimpleGraph Filter
open scoped Classical Topology

namespace Erdos600.Structural

variable {n r k : ℕ} {G : SimpleGraph (Fin n)} {x y a b : Fin n}

noncomputable def loadAt (G : SimpleGraph (Fin n)) (x : Fin n) :=
  G.edgeFinset.filter (fun e => book G e = {x})

def isolate (G : SimpleGraph (Fin n)) (x : Fin n) : SimpleGraph (Fin n) where
  Adj a b := G.Adj a b ∧ a ≠ x ∧ b ≠ x
  symm := by constructor; intro a b h; exact ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless := by constructor; intro a h; exact h.1.ne rfl

noncomputable def excise (G : SimpleGraph (Fin n)) (x : Fin n) := supported (isolate G x)

theorem excise_admissible (hg : Admissible G r) (x : Fin n) : Admissible (excise G x) r :=
  supported_admissible hg (fun _ _ h => h.1)

theorem excise_loss (hg : Admissible G r) (hab : G.Adj a b)
    (ha : a ≠ x) (hb : b ≠ x) (he : ¬ (excise G x).Adj a b) :
    pages G a b = {x} := by
  have hs : pages G a b ⊆ {x} := by
    intro z hz
    obtain ⟨hza,hzb⟩ := mem_pages.mp hz
    apply mem_singleton.mpr
    by_contra hn
    exact he ⟨⟨hab,ha,hb⟩,z,mem_pages.mpr ⟨⟨hza,ha,hn⟩,⟨hzb,hb,hn⟩⟩⟩
  exact eq_of_subset_of_card_le hs (by simpa using card_pos.mpr (hg hab).1)

theorem excise_cost (hg : Admissible G r) (x : Fin n) :
    G.edgeFinset.card ≤ (excise G x).edgeFinset.card + G.degree x + (loadAt G x).card := by
  have hs : G.edgeFinset ⊆ ((excise G x).edgeFinset ∪ cut x (G.neighborFinset x)) ∪
      loadAt G x := by
    intro e
    induction e using Sym2.ind with
    | h a b =>
      intro he
      have hab : G.Adj a b := mem_edgeFinset.mp he
      by_cases h : (excise G x).Adj a b
      · exact mem_union_left _ (mem_union_left _ (mem_edgeFinset.mpr h))
      by_cases ha : a = x
      · subst a
        exact mem_union_left _ (mem_union_right _ (mem_image.mpr
          ⟨b,(mem_neighborFinset ..).mpr hab,rfl⟩))
      by_cases hb : b = x
      · subst b
        exact mem_union_left _ (mem_union_right _ (mem_image.mpr
          ⟨a,(mem_neighborFinset ..).mpr hab.symm,Sym2.eq_swap⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨he,by rw [book_pair,excise_loss hg hab ha hb h]⟩)
  have hc : (cut x (G.neighborFinset x)).card ≤ G.degree x :=
    card_image_le.trans (card_neighborFinset_eq_degree ..).le
  exact ((card_le_card hs).trans (card_union_le ..)).trans
    (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add_left hc _)) _)

theorem excise_degree (hg : Admissible G r) (hn : y ≠ x) :
    G.degree y ≤ (excise G x).degree y + if G.Adj x y then r else 0 := by
  let F := if G.Adj x y then insert x (pages G x y) else ∅
  have hf : F.card ≤ if G.Adj x y then r else 0 := by
    unfold F
    split
    · next h => exact (card_insert_le ..).trans (hg h).2
    · simp
  have he : G.neighborFinset y ⊆ (excise G x).neighborFinset y ∪ F := by
    intro z hz
    have h : G.Adj y z := (mem_neighborFinset ..).mp hz
    by_cases h' : (excise G x).Adj y z
    · exact mem_union_left _ ((mem_neighborFinset ..).mpr h')
    apply mem_union_right
    by_cases hn' : z = x
    · subst z; simp [F,h.symm]
    have hp := excise_loss hg h hn hn' h'
    have hz' : x ∈ pages G y z := hp.symm ▸ mem_singleton_self _
    obtain ⟨hy,hz⟩ := mem_pages.mp hz'
    unfold F
    simp only [hy.symm,↓reduceIte]
    exact mem_insert_of_mem (mem_pages.mpr ⟨hz.symm,h⟩)
  have hh := ((card_le_card he).trans (card_union_le ..)).trans (Nat.add_le_add_left hf _)
  simpa only [card_neighborFinset_eq_degree] using hh

theorem isolated_clone (hg : Admissible G r) (hx : ∀ a, ¬ G.Adj x a) (hn : x ≠ y) :
    G.edgeFinset.card + G.degree y < eFunction n (r+1) := by
  let e := equivOfCardEq (show ({x} : Finset _).card = ({y} : Finset _).card by simp)
  have hs : Survives G {x} := by
    intro a b h _ _
    obtain ⟨z,hz⟩ := (hg h).1
    refine ⟨z,hz,?_⟩
    intro hx'
    have := (mem_pages.mp hz).1.symm
    rw [mem_singleton.mp hx'] at this
    exact hx _ this
  have ht : Thin G {y} := fun _ _ _ =>
    (card_le_card inter_subset_right).trans (card_singleton _).le
  have ha := (admissible_redirect e (by simp [hn]) hg hs ht).lt_threshold
  have hm := redirect_mass G e
  rw [mass_edges,mass_edges,mass_degree,mass_degree] at hm
  have hzero : G.degree x = 0 := by
    rw [← card_neighborFinset_eq_degree,card_eq_zero]
    ext a; simp [hx]
  simp [mass,entry,hx,hzero] at hm
  omega

theorem single_trade (hg : Admissible G r) (hn : x ≠ y) :
    G.edgeFinset.card + G.degree y <
      eFunction n (r+1) + G.degree x + (loadAt G x).card + if G.Adj x y then r else 0 := by
  have hi := isolated_clone (excise_admissible hg x)
    (fun _ h => h.1.2.1 rfl) hn
  have h₁ := excise_cost hg x
  have h₂ := excise_degree hg hn.symm
  omega


theorem load_sum (G : SimpleGraph (Fin n)) :
    ∑ x, (loadAt G x).card ≤ G.edgeFinset.card := by
  have hd : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (loadAt G) := by
    intro x _ y _ hne
    refine Finset.disjoint_left.mpr ?_
    intro e hx hy
    exact hne (Finset.singleton_injective ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2))
  rw [← card_biUnion hd]
  apply card_le_card
  intro e he
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp he
  exact (mem_filter.mp hx).1

def linkGraph (G : SimpleGraph (Fin n)) (x : Fin n) : SimpleGraph (Fin n) where
  Adj a b := G.Adj a b ∧ G.Adj x a ∧ G.Adj x b
  symm := by constructor; intro a b h; exact ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless := by constructor; intro a h; exact h.1.ne rfl

theorem load_local (hg : Admissible G r) (x : Fin n) :
    2*(loadAt G x).card ≤ G.degree x*(r-1) := by
  let L := linkGraph G x
  have hs : loadAt G x ⊆ L.edgeFinset := by
    intro e
    induction e using Sym2.ind with
    | h a b =>
      intro he
      obtain ⟨he,hp⟩ := mem_filter.mp he
      rw [book_pair] at hp
      have hh : x ∈ pages G a b := by rw [hp]; simp
      obtain ⟨ha,hb⟩ := mem_pages.mp hh
      exact mem_edgeFinset.mpr ⟨mem_edgeFinset.mp he,ha.symm,hb.symm⟩
  refine (Nat.mul_le_mul_left 2 (card_le_card hs)).trans ?_
  rw [← L.sum_degrees_eq_twice_card_edges]
  have h₁ : ∑ a, L.degree a ≤ ∑ a, if G.Adj x a then r-1 else 0 := by
    apply sum_le_sum
    intro a _
    rw [← card_neighborFinset_eq_degree]
    split
    · next h =>
      have hh : L.neighborFinset a ⊆ pages G x a := by
        intro b hb
        obtain ⟨hab,_,hxb⟩ := (mem_neighborFinset ..).mp hb
        exact mem_pages.mpr ⟨hxb,hab⟩
      have := (hg h).2
      exact (card_le_card hh).trans (by omega)
    · next h =>
      apply Nat.le_zero.mpr
      rw [card_eq_zero]
      exact eq_empty_iff_forall_notMem.mpr (fun b hb => h ((mem_neighborFinset ..).mp hb).2.1)
  have he : univ.filter (G.Adj x) = G.neighborFinset x := by ext; simp
  rw [← sum_filter,he,sum_const,smul_eq_mul,card_neighborFinset_eq_degree] at h₁
  exact h₁

theorem load_control (hg : Admissible G r)
    (he : G.edgeFinset.card + 1 = eFunction n r)
    (hk : eFunction n (r+1) < eFunction n r + k) (x y : Fin n) :
    G.degree y ≤ G.degree x + (loadAt G x).card + k + if G.Adj x y then r else 0 := by
  by_cases hn : x = y
  · subst y; omega
  have := single_trade hg hn
  omega

theorem min_degree_bound (hg : Admissible G r) (hr : 2 ≤ r)
    (he : G.edgeFinset.card + 1 = eFunction n r)
    (hk : eFunction n (r+1) < eFunction n r + k) (x y : Fin n) :
    2*G.degree y ≤ (r+1)*G.degree x + 2*(k+r) := by
  have h₁ := load_control hg he hk x y
  have h₂ := load_local hg x
  have h₃ : G.degree x*(r-1) + G.degree x = G.degree x*r := by
    rw [← Nat.mul_succ,show (r-1).succ = r by omega]
  split at h₁ <;> linarith

theorem max_degree_bound (hg : Admissible G r)
    (he : G.edgeFinset.card + 1 = eFunction n r)
    (hk : eFunction n (r+1) < eFunction n r + k) (y : Fin n) :
    n*G.degree y ≤ 3*G.edgeFinset.card + n*k + G.degree y*r := by
  have hh := sum_le_sum (s := univ) (fun x _ => load_control hg he hk x y)
  have hy : (univ.filter (fun x => G.Adj x y)) = G.neighborFinset y := by
    ext x; simp [G.adj_comm x y]
  rw [sum_const,sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,
    sum_const,sum_const,hy,card_neighborFinset_eq_degree,card_univ,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,G.sum_degrees_eq_twice_card_edges] at hh
  have := load_sum G
  omega


theorem total_degree_bound (hg : Admissible G r) (hr : 2 ≤ r)
    (he : G.edgeFinset.card + 1 = eFunction n r)
    (hk : eFunction n (r+1) < eFunction n r + k) (x : Fin n) :
    4*G.edgeFinset.card ≤ n*((r+1)*G.degree x + 2*(k+r)) := by
  have hh := sum_le_sum (s := univ) (fun y _ => min_degree_bound hg hr he hk x y)
  rw [← mul_sum,G.sum_degrees_eq_twice_card_edges,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul] at hh
  linarith

theorem degree_sparse (r k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), Admissible G r →
      G.edgeFinset.card + 1 = eFunction n r → eFunction n (r+1) < eFunction n r+k →
      ∀ y, (G.degree y : ℝ) ≤ c*n := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((k+r : ℝ)*2/c)
  filter_upwards [sparse r (show 0 < c/6 by positivity),eventually_ge_atTop N,
    eventually_ge_atTop 1] with n hs hn hn' G hg he hk y
  have h₁ := max_degree_bound hg he hk y
  have h₂ : G.degree y ≤ n := by simpa using card_le_univ (G.neighborFinset y)
  have hu : (n : ℝ)*G.degree y ≤ 3*G.edgeFinset.card + (n : ℝ)*k + (n : ℝ)*r := by
    exact_mod_cast h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h₂) _)
  have h₃ : ((k+r : ℝ)*2) < n*c :=
    (div_lt_iff₀ hc).mp (hN.trans_le (by exact_mod_cast hn))
  have hp : (0 : ℝ) < n := by exact_mod_cast hn'
  apply le_of_mul_le_mul_left _ hp
  linarith only [hu,hs G hg,mul_lt_mul_of_pos_left h₃ hp]

theorem degree_large (hr : 2 ≤ r) (k h T : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), Admissible G r →
      G.edgeFinset.card + 1 = eFunction n r → eFunction n (r+1) < eFunction n r+k →
      ∀ x, T*n^h < n*(G.degree x)^h := by
  filter_upwards [almost_quadratic hr h (T*(r+1)^h),almost_quadratic hr 1 (k+r),
    eventually_ge_atTop 1] with n h₁ h₂ hn G hg he hk x
  rw [← he,Nat.add_sub_cancel] at h₁ h₂
  rw [pow_one] at h₂
  have hc : (k+r)*n < G.edgeFinset.card := by
    apply Nat.lt_of_mul_lt_mul_left (a := n)
    convert! h₂ using 1
    ring
  have h₃ := total_degree_bound hg hr he hk x
  have h₄ : G.edgeFinset.card ≤ n*(r+1)*G.degree x := by linarith
  by_contra! bad
  have hh' := Nat.mul_le_mul_left n (Nat.pow_le_pow_left h₄ h)
  rw [mul_pow,mul_pow] at hh'
  rw [show 2*h = h+h by omega,pow_add] at h₁
  linarith only [h₁,hh',Nat.mul_le_mul_left (n^h*(r+1)^h) bad]

end Erdos600.Structural

/-! ## Edit distance lower bounds for cap-one graphs without light nonedges -/

open Finset SimpleGraph
open scoped Classical

namespace Erdos600.Structural

variable {n r s : ℕ} {G H : SimpleGraph (Fin n)} {x y a b : Fin n}

noncomputable def removed (G H : SimpleGraph (Fin n)) := G.edgeFinset \ H.edgeFinset

def NewEdge (G H : SimpleGraph (Fin n)) (x y : Fin n) : Prop := H.Adj x y ∧ ¬ G.Adj x y

def Centered (G H : SimpleGraph (Fin n)) (x : Fin n) : Prop :=
  ∀ a b, NewEdge G H a b → a = x ∨ b = x

def Heavy (G : SimpleGraph (Fin n)) (s : ℕ) : Prop :=
  ∀ x y, x ≠ y → ¬ G.Adj x y → s ≤ (pages G x y).card

theorem mem_removed : s(x,y) ∈ removed G H ↔ G.Adj x y ∧ ¬ H.Adj x y := by
  simp [removed]

theorem removed_lt (h : G.edgeFinset.card < H.edgeFinset.card) :
    (removed G H).card < (removed H G).card := by
  have ha := card_sdiff_add_card_inter G.edgeFinset H.edgeFinset
  have hb := card_sdiff_add_card_inter H.edgeFinset G.edgeFinset
  rw [inter_comm] at hb
  unfold removed
  omega

noncomputable def touch (G H : SimpleGraph (Fin n)) (x y : Fin n) :=
  (removed G H).filter (fun e => x ∈ e ∨ y ∈ e)

theorem one_edit_cost (hh : Admissible H r) (hg : Heavy G (s+r-1))
    (h : NewEdge G H x y) : s ≤ (touch G H x y).card := by
  let L := pages G x y \ pages H x y
  have hl : s ≤ L.card := by
    have := hg x y h.1.ne h.2
    have := (hh h.1).2
    have := card_sdiff_add_card_inter (pages G x y) (pages H x y)
    have := card_le_card (inter_subset_right (s₁ := pages G x y) (s₂ := pages H x y))
    unfold L
    omega
  let f := fun z => if H.Adj x z then s(y,z) else s(x,z)
  apply le_trans hl
  apply card_le_card_of_injOn f
  · intro z hz
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    obtain ⟨ha,hb⟩ := mem_pages.mp hz
    unfold f
    split
    · next ht =>
      exact mem_filter.mpr ⟨mem_removed.mpr ⟨hb,fun h => hz' (mem_pages.mpr ⟨ht,h⟩)⟩,by simp⟩
    · next ht => exact mem_filter.mpr ⟨mem_removed.mpr ⟨ha,ht⟩,by simp⟩
  intro u hu v hv he
  obtain ⟨ha,hb⟩ := mem_pages.mp (mem_sdiff.mp hu).1
  obtain ⟨hc,hd⟩ := mem_pages.mp (mem_sdiff.mp hv).1
  have := ha.ne
  have := hb.ne
  have := hc.ne
  have := hd.ne
  unfold f at he
  split_ifs at he <;> rw [Sym2.eq_iff] at he <;> grind

theorem disjoint_chord_cost (hh : Admissible H r) (hg : Heavy G (s+r-1))
    (h : NewEdge G H x y) (h' : NewEdge G H a b)
    (ha : x ≠ a) (hb : x ≠ b) (hc : y ≠ a) (hd : y ≠ b) :
    2*s ≤ (removed G H).card + 4 := by
  have hs : touch G H x y ∩ touch G H a b ⊆ {s(x,a),s(x,b),s(y,a),s(y,b)} := by
    intro e
    induction e using Sym2.ind with
    | h u v =>
      intro he
      obtain ⟨h₁,h₂⟩ := mem_inter.mp he
      have h₃ := (mem_filter.mp h₁).2
      have h₄ := (mem_filter.mp h₂).2
      simp only [Sym2.mem_iff] at h₃ h₄
      simp only [mem_insert,mem_singleton,Sym2.eq_iff]
      grind
  have hi := card_le_card hs
  have hu := card_le_card (show touch G H x y ∪ touch G H a b ⊆ removed G H from
    union_subset (filter_subset ..) (filter_subset ..))
  have hh' : ({s(x,a),s(x,b),s(y,a),s(y,b)} : Finset _).card ≤ 4 := by
    have := card_insert_le s(x,a) ({s(x,b),s(y,a),s(y,b)} : Finset _)
    have := card_insert_le s(x,b) ({s(y,a),s(y,b)} : Finset _)
    have := card_insert_le s(y,a) ({s(y,b)} : Finset _)
    have := card_singleton s(y,b)
    omega
  have := card_union_add_card_inter (touch G H x y) (touch G H a b)
  have := one_edit_cost hh hg h
  have := one_edit_cost hh hg h'
  omega

theorem center_or_disjoint (hA : 3 < (removed H G).card)
    (hp : ∀ x y a b, NewEdge G H x y → NewEdge G H a b →
      x = a ∨ x = b ∨ y = a ∨ y = b) : ∃ x, Centered G H x := by
  by_contra hn
  have hc (x) : ∃ a b, NewEdge G H a b ∧ a ≠ x ∧ b ≠ x := by
    by_contra! h
    exact hn ⟨x,fun a b hab => by specialize h a b hab; grind⟩
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (removed H G).card by omega)
  induction e using Sym2.ind with
  | h x y =>
    have hxy : NewEdge G H x y := mem_removed.mp he
    obtain ⟨a,b,hab,ha,hb⟩ := hc x
    have hz : ∃ z, z ≠ x ∧ z ≠ y ∧ NewEdge G H y z := by
      have := hp _ _ _ _ hxy hab
      have := hab.1.ne
      rcases (show y = a ∨ y = b by grind) with rfl | rfl
      · exact ⟨b,hb,hab.1.ne.symm,hab⟩
      exact ⟨a,ha,hab.1.ne,hab.1.symm,fun h => hab.2 h.symm⟩
    obtain ⟨z,hzx,hzy,hyz⟩ := hz
    obtain ⟨c,d,hcd,hc,hd⟩ := hc y
    have h₁ := hp _ _ _ _ hxy hcd
    have h₂ := hp _ _ _ _ hyz hcd
    have hsub : removed H G ⊆ {s(x,y),s(y,z),s(x,z)} := by
      intro f
      induction f using Sym2.ind with
      | h u v =>
        intro hf
        have huv : NewEdge G H u v := mem_removed.mp hf
        have := hp _ _ _ _ hxy huv
        have := hp _ _ _ _ hyz huv
        have := hp _ _ _ _ hcd huv
        have := huv.1.ne
        simp only [mem_insert,mem_singleton,Sym2.eq_iff]
        grind
    have := card_le_card hsub
    have := card_insert_le s(x,y) ({s(y,z),s(x,z)} : Finset _)
    have := card_insert_le s(y,z) ({s(x,z)} : Finset _)
    have := card_singleton s(x,z)
    omega


noncomputable def dropped (G H : SimpleGraph (Fin n)) (x : Fin n) :=
  G.neighborFinset x \ H.neighborFinset x

theorem mem_dropped : y ∈ dropped G H x ↔ G.Adj x y ∧ ¬ H.Adj x y := by
  simp [dropped]

theorem star_spokes (hh : Admissible H r) (hg : Heavy G (s+r-1))
    (hf : Centered G H x) (hgain : G.edgeFinset.card < H.edgeFinset.card) :
    s ≤ (dropped G H x).card := by
  by_contra! h
  have hs : removed H G ⊆ cut x (dropped H G x) := by
    intro e
    induction e using Sym2.ind with
    | h a b =>
      intro he
      have ha : NewEdge G H a b := mem_removed.mp he
      rcases hf _ _ ha with rfl | rfl
      · exact mem_image.mpr ⟨b,mem_dropped.mpr ha,rfl⟩
      exact mem_image.mpr ⟨a,mem_dropped.mpr ⟨ha.1.symm,fun h => ha.2 h.symm⟩,Sym2.eq_swap⟩
  have hx : (removed G H).card < (dropped H G x).card :=
    (removed_lt hgain).trans_le ((card_le_card hs).trans card_image_le)
  have he (y) (hy : y ∈ dropped H G x) :
      ∃ z, G.Adj x z ∧ G.Adj y z ∧ ¬ H.Adj y z := by
    obtain ⟨hy,hy'⟩ := mem_dropped.mp hy
    by_contra! he
    have hc : pages G x y ⊆ pages H x y ∪ dropped G H x := by
      intro z hz
      obtain ⟨hxz,hyz⟩ := mem_pages.mp hz
      by_cases hh : H.Adj x z
      · exact mem_union_left _ (mem_pages.mpr ⟨hh,he z hxz hyz⟩)
      exact mem_union_right _ (mem_dropped.mpr ⟨hxz,hh⟩)
    have := (card_le_card hc).trans (card_union_le ..)
    have := hg x y hy.ne hy'
    have := (hh hy).2
    omega
  choose! f h₁ h₂ h₃ using he
  apply hx.not_ge
  apply card_le_card_of_injOn (fun y => s(y,f y))
  · intro y hy
    exact mem_removed.mpr ⟨h₂ y hy,h₃ y hy⟩
  intro u hu v hv he
  rw [Sym2.eq_iff] at he
  rcases he with he | he
  · exact he.1
  exact ((mem_dropped.mp hu).2 (he.1.symm ▸ h₁ v hv)).elim

theorem star_support_cost (hg : Admissible G 2) (hh : Admissible H r)
    (hf : Centered G H x) :
    3*(dropped G H x).card ≤ 2*(removed G H).card := by
  let F := (removed G H).filter (fun e => x ∉ e)
  let S := dropped G H x
  have hsub : S ⊆ F.biUnion Sym2.toFinset := by
    intro y hy
    obtain ⟨hxy,hxy'⟩ := mem_dropped.mp hy
    obtain ⟨z,hz⟩ := (hg hxy).1
    obtain ⟨hxz,hyz⟩ := mem_pages.mp hz
    have hnot : ¬ H.Adj y z := by
      intro h
      obtain ⟨t,ht⟩ := (hh h).1
      obtain ⟨hyt,hzt⟩ := mem_pages.mp ht
      have ht' : t ≠ x := by intro he; subst t; exact hxy' hyt.symm
      have ht₁ : G.Adj y t := by
        by_contra hn
        exact (hf _ _ ⟨hyt,hn⟩).elim hxy.ne.symm ht'
      have ht₂ : G.Adj z t := by
        by_contra hn
        exact (hf _ _ ⟨hzt,hn⟩).elim hxz.ne.symm ht'
      exact ht' (unique_page hg hyz ht₁ ht₂ hxy.symm hxz.symm)
    refine mem_biUnion.mpr ⟨s(y,z),mem_filter.mpr ⟨mem_removed.mpr ⟨hyz,hnot⟩,?_⟩,?_⟩
    · simp [hxy.ne,hxz.ne]
    · simp
  have hb : S.card ≤ F.card*2 := by
    refine (card_le_card hsub).trans (union_bound ?_)
    intro e _
    induction e using Sym2.ind with
    | h a b =>
      rw [Sym2.toFinset_mk_eq]
      simpa using card_insert_le a ({b} : Finset _)
  have hh' : cut x S ∪ F ⊆ removed G H := by
    refine union_subset ?_ (filter_subset ..)
    intro e he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    exact mem_removed.mpr (mem_dropped.mp hy)
  have hd : Disjoint (cut x S) F := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hf).2 (by simp)
  have hcard : (cut x S).card = S.card := by
    apply card_image_of_injective
    intro a b he
    rw [Sym2.eq_iff] at he
    grind
  have ht := card_le_card hh'
  rw [card_union_of_disjoint hd,hcard] at ht
  change 3*S.card ≤ _
  omega

theorem edit_barrier (hg : Admissible G 2) (hh : Admissible H r)
    (hl : Heavy G (s+r-1)) (hgain : G.edgeFinset.card < H.edgeFinset.card) :
    2*s ≤ (removed G H).card + 4 ∨ 3*s ≤ 2*(removed G H).card := by
  by_cases hc : 2*s ≤ (removed G H).card + 4
  · exact .inl hc
  have hp (x y a b) (h : NewEdge G H x y) (h' : NewEdge G H a b) :
      x = a ∨ x = b ∨ y = a ∨ y = b := by
    by_contra! hn
    exact hc (disjoint_chord_cost hh hl h h' hn.1 hn.2.1 hn.2.2.1 hn.2.2.2)
  have hn := removed_lt hgain
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (removed H G).card by omega)
  induction e using Sym2.ind with
  | h x y =>
    have h' : NewEdge G H x y := mem_removed.mp he
    have := (one_edit_cost hh hl h').trans
      (card_le_card (show touch G H x y ⊆ removed G H from filter_subset ..))
    obtain ⟨a,ha⟩ := center_or_disjoint (by omega) hp
    exact .inr ((Nat.mul_le_mul_left 3 (star_spokes hh hl ha hgain)).trans
      (star_support_cost hg hh ha))

end Erdos600.Structural

/-! ## Testing the ratio limit by uneven duplication at twice the order -/

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

variable {n r : ℕ} {G : SimpleGraph (Fin n)} {D C : Finset (Fin n)}

noncomputable def biased (e : D ≃ C) : Fin (2*n) → Fin n :=
  Sum.elim id (redirect e) ∘
    (Fintype.equivOfCardEq (by simp [two_mul]) : Fin (2*n) ≃ Fin n ⊕ Fin n)

theorem biased_sum (e : D ≃ C) (f : Fin n → ℤ) :
    ∑ y, f (biased e y) = 2 * ∑ y, f y + ∑ y ∈ C, f y - ∑ y ∈ D, f y := by
  let F : Fin n ⊕ Fin n → ℤ := f ∘ Sum.elim id (redirect e)
  let a := (Fintype.equivOfCardEq (by simp [two_mul]) : Fin (2*n) ≃ Fin n ⊕ Fin n)
  change ∑ y, F (a y) = _
  rw [Equiv.sum_comp a F,Fintype.sum_sum_type]
  change ∑ y, f y + ∑ y, f (redirect e y) = _
  rw [redirect_sum]
  ring

theorem admissible_biased (hg : Admissible G r) (e : D ≃ C) :
    Admissible (G.comap (biased e)) (3*r-2) := by
  intro a b hab
  let S := pages G (biased e a) (biased e b)
  have he : pages (G.comap (biased e)) a b =
      univ.filter (fun z => biased e z ∈ S) := by
    ext z
    simp [comap_adj,S]
  have hc := biased_sum e (fun y => if y ∈ S then 1 else 0)
  simp only [sum_boole,filter_mem_eq_inter,univ_inter] at hc
  rw [he,← card_pos]
  have ha : G.Adj (biased e a) (biased e b) := hab
  have h₁ : 0 < S.card := card_pos.mpr (hg ha).1
  have h₂ : S.card < r := (hg ha).2
  have h₃ : (C ∩ S).card ≤ S.card := card_le_card inter_subset_right
  have h₄ : (D ∩ S).card ≤ S.card := card_le_card inter_subset_right
  omega

noncomputable def biasScore (G : SimpleGraph (Fin n)) (C D : Finset (Fin n)) : ℤ :=
  4*(mass G C univ - mass G D univ) + mass G C C + mass G D D - 2*mass G D C

theorem biased_mass (G : SimpleGraph (Fin n)) (e : D ≃ C) :
    mass (G.comap (biased e)) univ univ =
      4 * mass G univ univ + biasScore G C D := by
  have hrow (x : Fin (2*n)) : (∑ y, entry (G.comap (biased e)) x y) =
      ∑ y, entry G (biased e x) (biased e y) := rfl
  have hcol (A : Finset (Fin n)) :
      (∑ x ∈ A, ∑ y, entry G x (biased e y)) =
        2*mass G A univ + mass G A C - mass G A D := by
    simp_rw [biased_sum e (entry G _), sum_sub_distrib, sum_add_distrib, ← mul_sum]
    rfl
  unfold biasScore mass at *
  simp_rw [hrow]
  rw [biased_sum e (fun x => ∑ y, entry G x (biased e y)), hcol, hcol, hcol]
  change 2*(2*mass G univ univ + mass G univ C - mass G univ D) +
      (2*mass G C univ + mass G C C - mass G C D) -
      (2*mass G D univ + mass G D C - mass G D D) = _
  rw [mass_swap G univ C, mass_swap G univ D, mass_swap G C D]
  unfold mass
  ring

theorem bias_gain (hg : Admissible G r) (hcd : C.card = D.card) :
    8 * (G.edgeFinset.card : ℤ) + biasScore G C D ≤
      2 * ((eFunction (2*n) (3*r-2) - 1 : ℕ) : ℤ) := by
  let e : D ≃ C := Fintype.equivOfCardEq (by simp [hcd])
  have ha := (admissible_biased hg e).lt_threshold
  have hm := biased_mass G e
  rw [mass_edges,mass_edges] at hm
  omega

theorem quadr_gain (hg : Admissible G r) (hcd : C.card = D.card) :
    8 * (G.edgeFinset.card : ℤ) + mass G C C + mass G D D - 2*mass G D C ≤
      2 * ((eFunction (2*n) (3*r-2) - 1 : ℕ) : ℤ) := by
  have h := bias_gain hg hcd
  have h' := bias_gain hg hcd.symm
  unfold biasScore at *
  rw [mass_swap G C D] at h'
  omega

end Erdos600.Structural

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

variable {n m r s l : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}

theorem dens_mono (n : ℕ) (hrs : r ≤ s) : dens n r ≤ dens n s := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [count_eq,sub_le_sub_iff_right]
  exact_mod_cast threshold_mono hrs

theorem wide_expand (hg : Admissible G r) (hc : C.card = l) :
    2*(G.edgeFinset.card : ℤ) + 2*mass G C univ + mass G C C ≤
      2*((eFunction (n+l) (2*r) - 1 : ℕ) : ℤ) := by
  let e : Fin (n+l) ≃ Fin n ⊕ C := Fintype.equivOfCardEq (by simp [hc])
  have ha : Admissible (expand G e) (2*r) := by
    intro a b hab
    let S := pages G (plusMap e a) (plusMap e b)
    have he : pages (expand G e) a b =
        univ.filter (fun z => plusMap e z ∈ S) := by
      ext z
      simp [expand,comap_adj,S]
    have hp := plusMap_sum e (fun y => if y ∈ S then 1 else 0)
    simp only [sum_boole,filter_mem_eq_inter,univ_inter] at hp
    rw [he,← card_pos]
    have h : G.Adj (plusMap e a) (plusMap e b) := hab
    have h₁ : 0 < S.card := card_pos.mpr (hg h).1
    have h₂ : S.card < r := (hg h).2
    have h₃ : (C ∩ S).card ≤ S.card := card_le_card inter_subset_right
    omega
  have ht := ha.lt_threshold
  have hm := expand_mass G e
  rw [mass_edges,mass_edges] at hm
  omega

theorem wide_step (hr : 2 ≤ r) (hn : 3 ≤ n) (hm : n ≤ m) (hm' : m ≤ 2*n) : dens n r ≤ dens m (2*r) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
  by_cases hl : l < 2
  · rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
    · exact dens_mono n (by omega)
    exact (dens_step r (by omega)).trans (dens_mono _ (by omega))
  obtain ⟨G,hg,he⟩ := extremizer n r
  obtain ⟨C,hc,hC⟩ := standard_subset G (le_of_not_gt hl) univ
    (by rw [card_univ,Fintype.card_fin]; omega)
  unfold standardScore at hC
  rw [mass_edges,card_univ,Fintype.card_fin] at hC
  have hb := wide_expand hg hc
  have h₁ : (0 : ℤ) ≤ n*((n : ℤ)-1) := mul_nonneg (by positivity) (by omega)
  have ha : ((n : ℤ)+l)*((n : ℤ)+l+1)*G.edgeFinset.card ≤
      (n : ℤ)*(n+1)*((eFunction (n+l) (2*r) - 1 : ℕ) : ℤ) := by
    apply le_of_mul_le_mul_left _ (show (0 : ℤ) < (n : ℤ)-1 by omega)
    have h₂ : (0 : ℤ) ≤ l*((l : ℤ)-1)*G.edgeFinset.card :=
      mul_nonneg (mul_nonneg (by positivity) (by omega)) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hC (show (0 : ℤ) ≤ n+1 by positivity),
      mul_le_mul_of_nonneg_left hb
        (mul_nonneg h₁ (show (0 : ℤ) ≤ n+1 by positivity)),h₂]
  have hpos : 0 < n := by omega
  unfold dens count
  rw [← he,Nat.add_sub_cancel,div_le_div_iff₀ (by positivity) (by positivity),mul_comm,mul_comm
    (↑(eFunction (n+l) (2*r) - 1 : ℕ) : ℝ),Nat.cast_add]
  have ha' := (Int.cast_le (R := ℝ)).mpr ha
  push_cast at ha'
  exact ha'

theorem wide_orbit (k : ℕ) (hn : 3 ≤ n) (hm : n ≤ m) (hm' : m ≤ 2^k*n) :
    dens n 2 ≤ dens m (2^k*2) := by
  induction k generalizing m with
  | zero =>
    simp at hm'
    rw [le_antisymm hm hm']
    simp
  | succ k ih =>
    rw [pow_succ',mul_assoc] at hm' ⊢
    let t := min m (2^k*n)
    have ht : n ≤ t := le_min hm (Nat.le_mul_of_pos_left _ (by positivity))
    have hr : 2 ≤ 2^k*2 := Nat.le_mul_of_pos_left _ (by positivity)
    apply (ih ht (min_le_right ..)).trans
    apply wide_step hr (hn.trans ht) (min_le_left ..)
    unfold t
    omega

def RatioLimit (r : ℕ) : Prop :=
  Tendsto (fun n ↦ (eFunction n (r+1) : ℝ) / eFunction n r) atTop (𝓝 1)

theorem ratio_chain (hs : r ≤ s) (h : ∀ i, r ≤ i → i < s → RatioLimit i) :
    Tendsto (fun n ↦ (eFunction n s : ℝ) / eFunction n r) atTop (𝓝 1) := by
  induction s, hs using Nat.le_induction with
  | base =>
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    exact (div_self (show (eFunction n r : ℝ) ≠ 0 by exact_mod_cast (threshold_pos n r).ne')).symm
  | succ s hs ih =>
    have h' := (h s hs (Nat.lt_succ_self _)).mul (ih fun i hi hi' => h i hi (by omega))
    rw [one_mul] at h'
    apply h'.congr'
    filter_upwards with n
    have hp : (eFunction n s : ℝ) ≠ 0 := by exact_mod_cast (threshold_pos n s).ne'
    field_simp

theorem ratio_dens (hs : 2 ≤ s) (h : ∀ i, 2 ≤ i → i < s → RatioLimit i)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, dens n s ≤ (1+δ)*dens n 2 := by
  have hh := ratio_chain hs h
  filter_upwards [hh.eventually_lt_const (show (1 : ℝ) < 1+δ/2 by linarith),
    eventually_ge_atTop 3] with n hur hn
  have hp : (0 : ℝ) < eFunction n 2 := by exact_mod_cast threshold_pos n 2
  have hn' : 1 ≤ count n 2 := by
    have hpos := count_pos (le_refl 2) hn
    unfold count at *
    exact_mod_cast (show 1 ≤ eFunction n 2 - 1 by exact_mod_cast hpos)
  rw [div_lt_iff₀ hp] at hur
  unfold dens
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [count_eq] at hn'
  rw [count_eq,count_eq]
  nlinarith only [hur,mul_le_mul_of_nonneg_left hn' hd.le]

end Erdos600.Structural

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

variable {n m r s : ℕ}

theorem upper_records :
    ∃ᶠ n in atTop, ∀ m : ℕ, n ≤ m → dens m 2 ≤ dens n 2 := by
  by_contra h
  simp only [not_frequently,not_forall,not_le] at h
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine finite_escape (fun i => dens i 2) (N+3) (dens_pos le_rfl (by omega))
    (fun _ hx => dens_small 2 hx) ?_
  intro i hi
  obtain ⟨j,hj,h'⟩ := hN i (by omega)
  exact ⟨j,lt_of_le_of_ne hj (fun he => by subst j; exact lt_irrefl _ h'),h'.le⟩

theorem bias_from_density {δ : ℝ} (hd : 0 < δ) (hm : 3 ≤ m)
    (hu : dens (2*m) (3*r-2) ≤ (1+δ)^2 * dens m r)
    {G : SimpleGraph (Fin m)} (hg : Admissible G r)
    (he : G.edgeFinset.card + 1 = eFunction m r)
    (C D : Finset (Fin m)) (hcd : C.card = D.card) :
    (biasScore G C D : ℝ) ≤ 8*(2*δ+δ^2)*G.edgeFinset.card := by
  have hh := (Int.cast_le (R := ℝ)).mpr (bias_gain hg hcd)
  push_cast at hh
  have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hc : count (2*m) (3*r-2) ≤ 4*(1+δ)^2 * G.edgeFinset.card := by
    unfold dens at hu
    have hc' : count m r = G.edgeFinset.card := by
      unfold count
      rw [← he,Nat.add_sub_cancel]
    rw [hc',Nat.cast_mul,Nat.cast_ofNat,← mul_div_assoc,div_le_div_iff₀
      (by positivity) (by positivity)] at hu
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < m*(m+1 : ℝ) by positivity)
    linarith only [hu,show (0 : ℝ) ≤ m*(1+δ)^2*G.edgeFinset.card by positivity]
  unfold count at hc
  linarith only [hh,hc]

theorem ratio_bias_windows (k R : ℕ) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ i, 2 ≤ i → i < max (2^k*2) (3*R) → RatioLimit i) :
    ∃ᶠ n in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2^k*n →
      ∀ r : ℕ, 2 ≤ r → r ≤ R → ∀ G : SimpleGraph (Fin m), Admissible G r →
      G.edgeFinset.card + 1 = eFunction m r →
      ∀ C D : Finset (Fin m), C.card = D.card →
        (biasScore G C D : ℝ) ≤ 8*(2*δ+δ^2)*G.edgeFinset.card := by
  let s := max (2^k*2) (3*R)
  have hs : 2 ≤ s := (Nat.le_mul_of_pos_left 2 (show 0 < (2:ℕ)^k by positivity)).trans
    (le_max_left ..)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ratio_dens hs h hd)
  apply (upper_records.and_eventually (eventually_ge_atTop (N+3))).mono
  rintro n ⟨hrec,hn⟩ m hm hm' r hr hr' G hg he C D hcd
  have h₁ := (wide_orbit k (show 3 ≤ n by omega) hm hm').trans
    ((dens_mono m (le_max_left _ (3*R))).trans (hN m (by omega)))
  have h₂ : dens (2*m) (3*r-2) ≤ dens (2*m) s := dens_mono _
    (le_trans (show 3*r-2 ≤ 3*R by omega) (le_max_right ..))
  apply bias_from_density hd (by omega) _ hg he C D hcd
  rw [sq,mul_assoc]
  refine (h₂.trans (hN _ (by omega))).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact ((hrec (2*m) (by omega)).trans h₁).trans
    (mul_le_mul_of_nonneg_left (dens_mono _ hr) (by positivity))

end Erdos600.Structural

/-! ## Testing the degree sums of equal sets by cloning at a larger scale -/

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

variable {b n r : ℕ} {G : SimpleGraph (Fin n)} {D C : Finset (Fin n)}

noncomputable def scaleBias (b : ℕ) (e : D ≃ C) : Fin ((b+1)*n) → Fin n :=
  Sum.elim Prod.snd (redirect e) ∘
    (Fintype.equivOfCardEq (by simp [add_mul]) : Fin ((b+1)*n) ≃ (Fin b × Fin n) ⊕ Fin n)

theorem scaleBias_sum (b : ℕ) (e : D ≃ C) (f : Fin n → ℤ) :
    ∑ y, f (scaleBias b e y) =
      ((b : ℤ)+1) * ∑ y, f y + ∑ y ∈ C, f y - ∑ y ∈ D, f y := by
  let F : (Fin b × Fin n) ⊕ Fin n → ℤ := f ∘ Sum.elim Prod.snd (redirect e)
  let a := (Fintype.equivOfCardEq (by simp [add_mul]) : Fin ((b+1)*n) ≃ (Fin b × Fin n) ⊕ Fin n)
  change ∑ y, F (a y) = _
  rw [Equiv.sum_comp a F,Fintype.sum_sum_type,Fintype.sum_prod_type]
  change ∑ _ : Fin b, ∑ y, f y + ∑ y, f (redirect e y) = _
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,redirect_sum]
  ring

theorem admissible_scaleBias (hg : Admissible G r) (hb : 1 ≤ b) (e : D ≃ C) :
    Admissible (G.comap (scaleBias b e)) ((b+2)*r) := by
  intro a c hab
  let S := pages G (scaleBias b e a) (scaleBias b e c)
  have he : pages (G.comap (scaleBias b e)) a c =
      univ.filter (fun z => scaleBias b e z ∈ S) := by
    ext z
    simp [comap_adj,S]
  have hc := scaleBias_sum b e (fun y => if y ∈ S then 1 else 0)
  simp only [sum_boole,filter_mem_eq_inter,univ_inter] at hc
  rw [he,← card_pos]
  have ha : G.Adj (scaleBias b e a) (scaleBias b e c) := hab
  have h₁ : 0 < S.card := card_pos.mpr (hg ha).1
  have h₂ : S.card < r := (hg ha).2
  have h₃ : (C ∩ S).card ≤ S.card := card_le_card inter_subset_right
  have h₄ : (D ∩ S).card ≤ S.card := card_le_card inter_subset_right
  have h₅ := Nat.mul_le_mul_right S.card hb
  have h₆ := Nat.mul_lt_mul_of_pos_left h₂ (show 0 < b+2 by omega)
  simp only [add_mul,one_mul] at h₅ h₆ hc
  rw [add_mul b 2 r]
  omega

theorem scaleBias_mass (G : SimpleGraph (Fin n)) (b : ℕ) (e : D ≃ C) :
    mass (G.comap (scaleBias b e)) univ univ =
      ((b : ℤ)+1)^2 * mass G univ univ +
      2*((b : ℤ)+1)*(mass G C univ - mass G D univ) + mass G C C + mass G D D
      - 2*mass G D C := by
  have hrow (x : Fin ((b+1)*n)) : (∑ y, entry (G.comap (scaleBias b e)) x y) =
      ∑ y, entry G (scaleBias b e x) (scaleBias b e y) := rfl
  have hcol (A : Finset (Fin n)) :
      (∑ x ∈ A, ∑ y, entry G x (scaleBias b e y)) =
        ((b : ℤ)+1)*mass G A univ + mass G A C - mass G A D := by
    simp_rw [scaleBias_sum b e (entry G _), sum_sub_distrib, sum_add_distrib, ← mul_sum]
    rfl
  unfold mass at *
  simp_rw [hrow]
  rw [scaleBias_sum b e (fun x => ∑ y, entry G x (scaleBias b e y)), hcol, hcol, hcol]
  change ((b : ℤ)+1)*(((b : ℤ)+1)*mass G univ univ + mass G univ C - mass G univ D) +
      (((b : ℤ)+1)*mass G C univ + mass G C C - mass G C D) -
      (((b : ℤ)+1)*mass G D univ + mass G D C - mass G D D) = _
  rw [mass_swap G univ C, mass_swap G univ D, mass_swap G C D]
  unfold mass
  ring

end Erdos600.Structural

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

variable {b n r : ℕ} {G : SimpleGraph (Fin n)} {D C : Finset (Fin n)}

theorem mass_upper (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    mass G A B ≤ 2*(G.edgeFinset.card : ℤ) := by
  have h (S T : Finset (Fin n)) :
      mass G S T + mass G Sᶜ T = mass G univ T := sum_add_sum_compl S _
  have h₁ := h A B
  have h₂ := h B univ
  rw [mass_edges] at h₂
  rw [mass_swap G univ B] at h₁
  linarith only [h₁,h₂,mass_nonneg G Aᶜ B,mass_nonneg G Bᶜ univ]

theorem scaleBias_gain (hg : Admissible G r) (hb : 1 ≤ b) (hcd : C.card = D.card) :
    ((b : ℤ)+1)^2 * G.edgeFinset.card +
      ((b : ℤ)+1)*(mass G C univ - mass G D univ) ≤
      ((eFunction ((b+1)*n) ((b+2)*r) - 1 : ℕ) : ℤ) + 2*(G.edgeFinset.card : ℤ) := by
  let e : D ≃ C := Fintype.equivOfCardEq (by simp [hcd])
  have ha := (admissible_scaleBias hg hb e).lt_threshold
  have hm := scaleBias_mass G b e
  rw [mass_edges,mass_edges] at hm
  have hh := Int.ofNat_le.mpr (Nat.le_sub_one_of_lt ha)
  linarith! only [hm,hh,mass_upper G D C,mass_nonneg G C C,mass_nonneg G D D]

end Erdos600.Structural

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

variable {b n m r s : ℕ}

theorem scale_density_bound {δ : ℝ} (hd : 0 < δ) (hm : 3 ≤ m) (hb : 1 ≤ b)
    (hu : dens ((b+1)*m) ((b+2)*r) ≤ (1+δ)^2 * dens m r) :
    count ((b+1)*m) ((b+2)*r) ≤ ((b : ℝ)+1)^2*(1+δ)^2 * count m r := by
  have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hc : 0 ≤ count m r := by unfold count; positivity
  unfold dens at hu
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,← mul_div_assoc,div_le_div_iff₀
    (by positivity) (by positivity)] at hu
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < m*(m+1 : ℝ) by positivity)
  have h₁ : (0 : ℝ) ≤ b*(b+1 : ℝ)*m*(1+δ)^2*count m r := by positivity
  linarith only [hu,h₁]

theorem scale_degree_bound {δ : ℝ} (hd : 0 < δ) (hm : 3 ≤ m) (hb : 1 ≤ b)
    (hd' : ((b : ℝ)+1)^2*(2*δ+δ^2) ≤ 1)
    (hu : dens ((b+1)*m) ((b+2)*r) ≤ (1+δ)^2 * dens m r)
    {G : SimpleGraph (Fin m)} (hg : Admissible G r)
    (he : G.edgeFinset.card + 1 = eFunction m r)
    (C D : Finset (Fin m)) (hcd : C.card = D.card) :
    ((b : ℝ)+1)*((mass G C univ : ℝ)-mass G D univ) ≤ 3*G.edgeFinset.card := by
  have hh := (Int.cast_le (R := ℝ)).mpr (scaleBias_gain hg hb hcd)
  push_cast at hh
  have hc := scale_density_bound hd hm hb hu
  unfold count at hc
  rw [← he,Nat.add_sub_cancel] at hc
  linarith only [hh,hc,mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) G.edgeFinset.card)]

theorem degree_windows (k R : ℕ) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i, 2 ≤ i → RatioLimit i) :
    ∃ᶠ n in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2^k*n →
      ∀ r : ℕ, 2 ≤ r → r ≤ R → ∀ G : SimpleGraph (Fin m), Admissible G r →
      G.edgeFinset.card + 1 = eFunction m r →
      ∀ C D : Finset (Fin m), C.card = D.card →
        (mass G C univ : ℝ) - mass G D univ ≤ ε*G.edgeFinset.card := by
  obtain ⟨b,hb⟩ := exists_nat_gt (3/ε)
  have hb' : 1 ≤ b := by exact_mod_cast (show (0 : ℝ) < b by exact lt_trans (by positivity) hb)
  let δ : ℝ := 1/(3*((b : ℝ)+1)^2)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : ((b : ℝ)+1)^2*(2*δ+δ^2) ≤ 1 := by
    have hh : δ ≤ 1 := by
      unfold δ
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) b]
    have hi : ((b : ℝ)+1)^2*(3*δ) = 1 := by unfold δ; field_simp
    exact (mul_le_mul_of_nonneg_left (show 2*δ+δ^2 ≤ 3*δ by nlinarith)
      (sq_nonneg _)).trans_eq hi
  let s := max (2^k*2) ((b+2)*R)
  have hs : 2 ≤ s := (Nat.le_mul_of_pos_left 2 (show 0 < (2:ℕ)^k by positivity)).trans
    (le_max_left ..)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ratio_dens hs (fun i hi _ => h i hi) hd)
  apply (upper_records.and_eventually (eventually_ge_atTop (N+3))).mono
  rintro n ⟨hrec,hn⟩ m hm hm' r hr hr' G hg he C D hcd
  have h₁ := (wide_orbit k (show 3 ≤ n by omega) hm hm').trans
    ((dens_mono m (le_max_left _ ((b+2)*R))).trans (hN m (by omega)))
  have ht : n ≤ (b+1)*m := hm.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h₂ : dens ((b+1)*m) ((b+2)*r) ≤ dens ((b+1)*m) s := dens_mono _
    (le_trans (Nat.mul_le_mul_left _ hr') (le_max_right ..))
  have hu : dens ((b+1)*m) ((b+2)*r) ≤ (1+δ)^2 * dens m r := by
    rw [sq,mul_assoc]
    refine (h₂.trans (hN _ (by omega))).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact ((hrec _ ht).trans h₁).trans (mul_le_mul_of_nonneg_left (dens_mono _ hr) (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < (b : ℝ)+1 by positivity)
  apply (scale_degree_bound hd (by omega) hb' hd' hu hg he C D hcd).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [(div_lt_iff₀ hε).mp hb]

end Erdos600.Structural

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

variable {n : ℕ}

theorem centered_abs (d : Fin n → ℝ) (hz : ∑ x, d x = 0)
    {M : ℝ} (hd : ∀ C D : Finset (Fin n), C.card = D.card →
      ∑ x ∈ C, d x - ∑ x ∈ D, d x ≤ M) :
    ∑ x, |d x| ≤ 2*M := by
  let A := univ.filter (fun x => 0 ≤ d x)
  have ha (x) (hx : x ∈ A) := (mem_filter.mp hx).2
  have hb (x) (hx : x ∈ Aᶜ) : d x ≤ 0 := by
    exact le_of_not_ge (fun h => mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hs := sum_add_sum_compl A d
  rw [hz] at hs
  have ht : ∑ x ∈ A, d x ≤ M := by
    rcases le_total A.card Aᶜ.card with h|h
    · obtain ⟨D,hD,hc⟩ := exists_subset_card_eq h
      have hh := hd A D hc.symm
      have hu := sum_nonpos (s := D) (f := d) (fun x hx => hb x (hD hx))
      linarith
    · obtain ⟨C,hC,hc⟩ := exists_subset_card_eq h
      have hh := hd C Aᶜ hc
      have hu := sum_nonneg (s := C) (f := d) (fun x hx => ha x (hC hx))
      linarith
  rw [← sum_add_sum_compl A (fun x => |d x|)]
  rw [sum_congr rfl (fun x hx => abs_of_nonneg (ha x hx)),
    sum_congr rfl (fun x hx => abs_of_nonpos (hb x hx)), sum_neg_distrib]
  linarith

theorem regular_windows (k R : ℕ) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i, 2 ≤ i → RatioLimit i) :
    ∃ᶠ n in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2^k*n →
      ∀ r : ℕ, 2 ≤ r → r ≤ R → ∀ G : SimpleGraph (Fin m), Admissible G r →
      G.edgeFinset.card + 1 = eFunction m r →
      ∑ x, |(G.degree x : ℝ) - 2*G.edgeFinset.card/m| ≤ ε*G.edgeFinset.card := by
  apply ((degree_windows k R (half_pos hε) h).and_eventually (eventually_ge_atTop 1)).mono
  rintro n ⟨hn,hn'⟩ m hm hm' r hr hr' G hg he
  have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [show ε*G.edgeFinset.card = 2*(ε/2 * G.edgeFinset.card) by ring]
  apply centered_abs
  · rw [sum_sub_distrib,← Nat.cast_sum,G.sum_degrees_eq_twice_card_edges,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  intro C D hc
  have hb := hn m hm hm' r hr hr' G hg he C D hc
  rw [mass_degree,mass_degree] at hb
  push_cast at hb
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,hc]
  linarith only [hb]

end Erdos600.Structural

/-! ## Combining two neighborhoods when short paths have few intersections -/

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

variable {n r : ℕ} {G H : SimpleGraph (Fin n)} {x y a b : Fin n} {Y : Finset (Fin n)}

theorem spoke_pages (hx : x ∉ Y) (ha : x ≠ a) :
    pages (spokes G x Y) x a = pages G x a ∪ (Y.filter (G.Adj a)) := by
  ext z
  by_cases hz : x = z
  · subst z
    simp [hx]
  simp only [mem_pages,mem_union,mem_filter,spokes_adj]
  grind

theorem join_spokes (hg : Admissible G r)
    (hy : ∀ a ∈ Y, x ≠ a ∧ ¬ G.Adj x a)
    (hold : ∀ a, G.Adj x a → (Y.filter (G.Adj a)).card ≤ 1)
    (hnew : ∀ a ∈ Y, (pages G x a ∪ Y.filter (G.Adj a)).Nonempty ∧
      (pages G x a ∪ Y.filter (G.Adj a)).card ≤ r) :
    Admissible (spokes G x Y) (r+1) := by
  have hx : x ∉ Y := fun h => (hy _ h).1 rfl
  have hcenter (a) (ha : (spokes G x Y).Adj x a) :
      (pages (spokes G x Y) x a).Nonempty ∧ (pages (spokes G x Y) x a).card < r+1 := by
    rw [spoke_pages hx ha.ne]
    by_cases h : G.Adj x a
    · have h₁ := (hg h).2
      have h₂ := hold a h
      exact ⟨(hg h).1.mono subset_union_left,(card_union_le ..).trans_lt (by omega)⟩
    have hm : a ∈ Y := by rw [spokes_adj] at ha; grind
    exact ⟨(hnew a hm).1,Nat.lt_succ_iff.mpr (hnew a hm).2⟩
  intro u v h
  by_cases hu : u = x
  · subst u; exact hcenter _ h
  by_cases hv : v = x
  · subst v; rw [pages_swap]; exact hcenter _ h.symm
  have he : G.Adj u v := by simpa [spokes_adj,hu,hv] using h
  have hs : pages G u v ⊆ pages (spokes G x Y) u v := pages_mono (fun _ _ h => Or.inl h)
  have ht : pages (spokes G x Y) u v ⊆ insert x (pages G u v) := by
    intro z hz
    simp only [mem_insert,mem_pages,spokes_adj] at *
    grind
  exact ⟨(hg he).1.mono hs,((card_le_card ht).trans (card_insert_le _ _)).trans_lt
    (Nat.succ_lt_succ (hg he).2)⟩

def Loose (G : SimpleGraph (Fin n)) (x y : Fin n) : Prop :=
  ¬ G.Adj x y ∧ (∀ a, G.Adj x a → ¬ G.Adj y a) ∧
    (∀ a, G.Adj x a → (pages G y a).card ≤ 1) ∧
    (∀ a, G.Adj y a → (pages G x a).card ≤ 1)

theorem link_filter (G : SimpleGraph (Fin n)) (a y : Fin n) :
    (G.neighborFinset y).filter (G.Adj a) = pages G y a := by ext; simp

theorem loose_gain (hg : Admissible G r) (hl : Loose G x y) :
    G.edgeFinset.card + G.degree y < eFunction n (r+1) := by
  have hy : ∀ a ∈ G.neighborFinset y, x ≠ a ∧ ¬ G.Adj x a := by
    intro a ha
    have h := (mem_neighborFinset ..).mp ha
    exact ⟨fun he => hl.1 (he ▸ h.symm),fun he => hl.2.1 a he h⟩
  have hs := join_spokes hg hy (fun a ha => by rw [link_filter]; exact hl.2.2.1 a ha)
    (fun a ha => by
      rw [link_filter]
      have h := (mem_neighborFinset ..).mp ha
      have h₁ := hl.2.2.2 a h
      have h₂ := (hg h).2
      exact ⟨(hg h).1.mono subset_union_right,(card_union_le ..).trans (by omega)⟩)
  have he := hs.lt_threshold
  rw [spokes_card hy,card_neighborFinset_eq_degree] at he
  exact he

theorem degree_loss (hh : H ≤ G) (x : Fin n) :
    G.degree x ≤ H.degree x + (G.edgeFinset.card - H.edgeFinset.card) := by
  let S := G.neighborFinset x \ H.neighborFinset x
  have ht : cut x S ⊆ G.edgeFinset \ H.edgeFinset := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    simpa [mem_edgeFinset,S] using ha
  have hc : (cut x S).card = S.card := by
    apply card_image_of_injective
    intro a b hab
    simp at hab
    grind
  have hle := card_le_card ht
  rw [hc,card_sdiff_of_subset (edgeFinset_mono hh)] at hle
  have hs : G.neighborFinset x ⊆ H.neighborFinset x ∪ S := by
    intro a ha
    by_cases hb : a ∈ H.neighborFinset x
    · exact mem_union_left _ hb
    exact mem_union_right _ (mem_sdiff.mpr ⟨ha,hb⟩)
  simpa only [card_neighborFinset_eq_degree] using
    (((card_le_card hs).trans (card_union_le ..)).trans (Nat.add_le_add_left hle _))

end Erdos600.Structural

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

variable {n r k : ℕ} {G H : SimpleGraph (Fin n)} {x y : Fin n} {U : Finset (Fin n)}

def Breaks (G : SimpleGraph (Fin n)) (x y : Fin n) (U : Finset (Fin n)) : Prop :=
  (∀ a ∉ U, G.Adj x a → ¬ G.Adj y a) ∧
  (∀ a ∉ U, G.Adj x a → (pages G y a \ U).card ≤ 1) ∧
  (∀ a ∉ U, G.Adj y a → (pages G x a \ U).card ≤ 1)

noncomputable def bothCut (G : SimpleGraph (Fin n)) (x y : Fin n) (U : Finset (Fin n)) :=
  (cut x (insert y U) ∪ cut y U) ∩ G.edgeFinset

theorem bothCut_loose (h : Breaks G x y U) :
    Loose (repaired G (bothCut G x y U)) x y := by
  let F := bothCut G x y U
  let H := repaired G F
  have hh : H ≤ G := repaired_le ..
  have he {a b} (ha : H.Adj a b) : s(a,b) ∉ cut x (insert y U) ∪ cut y U :=
    fun ht => (deleteEdges_adj.mp ha.1).2 (show s(a,b) ∈ F from
      mem_inter.mpr ⟨ht,mem_edgeFinset.mpr (hh ha)⟩)
  have hx {a} (ha : H.Adj x a) : a ∉ insert y U :=
    fun ht => he ha (mem_union_left _ (mem_image.mpr ⟨a,ht,rfl⟩))
  have hy {a} (ha : H.Adj y a) : a ∉ U :=
    fun ht => he ha (mem_union_right _ (mem_image.mpr ⟨a,ht,rfl⟩))
  have hx' {a} (ha : H.Adj x a) : a ∉ U := fun ht => hx ha (mem_insert_of_mem ht)
  refine ⟨fun ha => hx ha (mem_insert_self ..),fun a ha hb => h.1 a (hx' ha) (hh ha) (hh hb),
    fun a ha => ?_,fun a ha => ?_⟩
  · apply le_trans _ (h.2.1 a (hx' ha) (hh ha))
    exact card_le_card fun z hz => mem_sdiff.mpr ⟨pages_mono hh hz,hy (mem_pages.mp hz).1⟩
  · apply le_trans _ (h.2.2 a (hy ha) (hh ha))
    exact card_le_card fun z hz => mem_sdiff.mpr ⟨pages_mono hh hz,hx' (mem_pages.mp hz).1⟩

theorem merge_gain (hg : Admissible G r) (h : Breaks G x y U) :
    G.edgeFinset.card + G.degree y <
      eFunction n (r+1) + 2*((2*U.card+1)*(2*r-1)) := by
  let F := bothCut G x y U
  let H := repaired G F
  have hh : H ≤ G := repaired_le ..
  have ha : Admissible H r := supported_admissible hg (deleteEdges_le _)
  have hs : F.card ≤ 2*U.card+1 := by
    refine (card_le_card inter_subset_left).trans ((card_union_le ..).trans ?_)
    have h₁ : (cut x (insert y U)).card ≤ U.card+1 := card_image_le.trans (card_insert_le ..)
    have h₂ : (cut y U).card ≤ U.card := card_image_le
    omega
  have hc : G.edgeFinset.card ≤ H.edgeFinset.card + (2*U.card+1)*(2*r-1) :=
    (exact_repair_cost hg F inter_subset_right).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _)
  have h₁ := loose_gain ha (bothCut_loose h)
  have h₂ := degree_loss hh y
  omega

theorem break_count (hg : Admissible G r) (he : G.edgeFinset.card + 1 = eFunction n r)
    (hk : eFunction n (r+1) < eFunction n r + k) (h : Breaks G x y U) :
    G.degree y < k + 2*((2*U.card+1)*(2*r-1)) := by
  have := merge_gain hg h
  omega

theorem break_large (hr : 2 ≤ r) (k p T : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), Admissible G r →
      G.edgeFinset.card + 1 = eFunction n r → eFunction n (r+1) < eFunction n r+k →
      ∀ x y U, Breaks G x y U → T*n^p < n*U.card^p := by
  let c := k+2*(2*r-1)
  let d := c+4*(2*r-1)
  filter_upwards [degree_large hr k p (T*d^p),degree_large hr k 1 c,
    eventually_gt_atTop 0] with n hh hh' hn G hg he hk x y U h
  have ht := break_count hg he hk h
  have hu : c < G.degree y := by
    have := hh' G hg he hk y
    rw [pow_one,pow_one,mul_comm] at this
    exact Nat.lt_of_mul_lt_mul_left this
  have hv : 0 < U.card := by
    by_contra! h
    have hz : U.card = 0 := by omega
    rw [hz] at ht
    unfold c at hu
    omega
  have hd : G.degree y ≤ d*U.card := by
    have hh : c ≤ c*U.card := Nat.le_mul_of_pos_right _ hv
    unfold d
    unfold c at hh ⊢
    linarith only [ht,hh]
  have hi := Nat.mul_le_mul_left n (Nat.pow_le_pow_left hd p)
  rw [mul_pow] at hi
  by_contra! hb
  linarith only [hi,hh G hg he hk y,Nat.mul_le_mul_left (d^p) hb]

end Erdos600.Structural

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

variable {n r : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n} {U : Finset (Fin n)}

def ShortRoute (G : SimpleGraph (Fin n)) (x y : Fin n) (B : Finset (Fin n)) : Prop :=
  x ∉ B ∧ y ∉ B ∧
  ((∃ z, B = {z} ∧ z ∈ pages G x y) ∨
    ∃ a b c, B = {a,b,c} ∧ b ≠ c ∧
      ((G.Adj x a ∧ b ∈ pages G y a ∧ c ∈ pages G y a) ∨
        (G.Adj y a ∧ b ∈ pages G x a ∧ c ∈ pages G x a)))

def RoutePacking (G : SimpleGraph (Fin n)) (x y : Fin n) (P : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ P, ShortRoute G x y B) ∧ ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B

theorem maximal_routes (G : SimpleGraph (Fin n)) (x y : Fin n) :
    ∃ P, RoutePacking G x y P ∧ ∀ B, ShortRoute G x y B → ¬ Disjoint B (P.biUnion id) := by
  let A := univ.filter (RoutePacking G x y)
  have he : RoutePacking G x y ∅ := by simp [RoutePacking]
  obtain ⟨P,hP,hmax⟩ := exists_max_image A Finset.card ⟨∅,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have hp := (mem_filter.mp hP).2
  refine ⟨P,hp,?_⟩
  intro B hB hd
  have hb : B.Nonempty := by
    rcases hB.2.2 with ⟨z,rfl,_⟩ | ⟨a,b,c,rfl,_⟩ <;> simp
  obtain ⟨a,ha⟩ := hb
  have hn : B ∉ P := fun h =>
    Finset.disjoint_left.mp hd ha (mem_biUnion.mpr ⟨B,h,ha⟩)
  have hd' (T) (ht : T ∈ P) : Disjoint B T :=
    Disjoint.mono_right (fun u hu => mem_biUnion.mpr ⟨T,ht,hu⟩) hd
  have hf : RoutePacking G x y (insert B P) := by
    constructor
    · intro T ht
      rcases mem_insert.mp ht with rfl | ht'
      · exact hB
      exact hp.1 T ht'
    · intro T ht S hs hne
      rcases mem_insert.mp ht with heq | ht' <;> rcases mem_insert.mp hs with heq' | hs'
      · exact (hne (heq.trans heq'.symm)).elim
      · subst T; exact hd' S hs'
      · subst S; exact (hd' T ht').symm
      exact hp.2 T ht' S hs' hne
  have := hmax _ (mem_filter.mpr ⟨mem_univ _,hf⟩)
  rw [card_insert_of_notMem hn] at this
  omega

theorem routes_break (G : SimpleGraph (Fin n)) (x y : Fin n) :
    ∃ P U, RoutePacking G x y P ∧ Breaks G x y U ∧ U.card ≤ 3*P.card+2 := by
  obtain ⟨P,hp,ht⟩ := maximal_routes G x y
  let U := insert x (insert y (P.biUnion id))
  have no (B : Finset (Fin n)) (h : ShortRoute G x y B) (hd : ∀ a ∈ B, a ∉ U) : False :=
    ht B h (disjoint_left.mpr fun {a} ha hu => hd a ha (mem_insert_of_mem (mem_insert_of_mem hu)))
  have ht' (a b c) (ha : a ∉ U) (hb : b ∉ U) (hc : c ∉ U)
      (h : (G.Adj x a ∧ b ∈ pages G y a ∧ c ∈ pages G y a) ∨
        (G.Adj y a ∧ b ∈ pages G x a ∧ c ∈ pages G x a)) : b = c := by
    by_contra hn
    have hh : ∀ z ∈ ({a,b,c} : Finset _), z ∉ U := by simp [ha,hb,hc]
    exact no _ ⟨fun hx => hh x hx (mem_insert_self ..),
      fun hy => hh y hy (mem_insert_of_mem (mem_insert_self ..)),.inr ⟨a,b,c,rfl,hn,h⟩⟩ hh
  refine ⟨P,U,hp,⟨?_,?_,?_⟩,?_⟩
  · intro a ha hx hy
    exact no {a} ⟨by simp [hx.ne],by simp [hy.ne],.inl ⟨a,rfl,mem_pages.mpr ⟨hx,hy⟩⟩⟩
      (by simp [ha])
  · intro a ha hx
    apply card_le_one.mpr
    intro b hb c hc
    exact ht' a b c ha (mem_sdiff.mp hb).2 (mem_sdiff.mp hc).2
      (.inl ⟨hx,(mem_sdiff.mp hb).1,(mem_sdiff.mp hc).1⟩)
  · intro a ha hy
    apply card_le_one.mpr
    intro b hb c hc
    exact ht' a b c ha (mem_sdiff.mp hb).2 (mem_sdiff.mp hc).2
      (.inr ⟨hy,(mem_sdiff.mp hb).1,(mem_sdiff.mp hc).1⟩)
  · have hh : (P.biUnion id).card ≤ P.card*3 := by
      apply union_bound
      intro B hB
      rcases (hp.1 B hB).2.2 with ⟨z,rfl,_⟩ | ⟨a,b,c,rfl,_⟩
      · simp
      simp only [id_eq]
      have h₁ := card_insert_le a ({b,c} : Finset _)
      have h₂ := card_insert_le b ({c} : Finset _)
      rw [card_singleton] at h₂
      omega
    unfold U
    have h₁ := card_insert_le x (insert y (P.biUnion id))
    have h₂ := card_insert_le y (P.biUnion id)
    omega

end Erdos600.Structural

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

variable {r : ℕ}

theorem robust_routes (hr : 2 ≤ r) (k p T : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), Admissible G r →
      G.edgeFinset.card + 1 = eFunction n r → eFunction n (r+1) < eFunction n r+k →
      ∀ x y, ∃ P, RoutePacking G x y P ∧ T*n^p < n*P.card^p := by
  filter_upwards [break_large hr k p (T*5^p),break_large hr k 1 2,
    eventually_gt_atTop 0] with n hh hh' hn G hg he hk x y
  obtain ⟨P,U,hp,hu,hc⟩ := routes_break G x y
  refine ⟨P,hp,?_⟩
  have ht := hh G hg he hk x y U hu
  have h₁ := hh' G hg he hk x y U hu
  rw [pow_one,pow_one,mul_comm] at h₁
  have h₂ := Nat.lt_of_mul_lt_mul_left h₁
  have h₃ := Nat.mul_le_mul_left n (Nat.pow_le_pow_left (show U.card ≤ 5*P.card by omega) p)
  rw [mul_pow] at h₃
  by_contra! h
  linarith only [ht,h₃,Nat.mul_le_mul_left (5^p) h]

end Erdos600.Structural

/-! ## Exact one-vertex replacement allowing restoration of a private triangle -/

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

variable {n r : ℕ} {G H : SimpleGraph (Fin n)} {x a b : Fin n} {Y : Finset (Fin n)}

def ChoiceLink (G : SimpleGraph (Fin n)) (r : ℕ) (x : Fin n) (Y : Finset (Fin n)) : Prop :=
  x ∉ Y ∧ ∀ a ∈ Y, (Y.filter (G.Adj a)).Nonempty ∧ (Y.filter (G.Adj a)).card ≤ r

noncomputable def lostAt (G : SimpleGraph (Fin n)) (x : Fin n) (Y : Finset (Fin n)) :=
  (loadAt G x).filter (fun e => ¬ e.toFinset ⊆ Y)

noncomputable def reconnect (G : SimpleGraph (Fin n)) (x : Fin n) (Y : Finset (Fin n)) :=
  spokes (isolate G x) x Y

theorem mem_lostAt : s(a,b) ∈ lostAt G x Y ↔
    G.Adj a b ∧ pages G a b = {x} ∧ ¬ (a ∈ Y ∧ b ∈ Y) := by
  simp [lostAt,loadAt,book_pair,Sym2.toFinset_mk_eq,insert_subset_iff,and_assoc]

theorem reconnect_center (hx : x ∉ Y) :
    (reconnect G x Y).Adj x a ↔ a ∈ Y := by
  have hh : a ∈ Y → x ≠ a := by rintro h rfl; exact hx h
  simp only [reconnect,spokes_adj,isolate]
  grind

theorem reconnect_outer (ha : a ≠ x) (hb : b ≠ x) :
    (reconnect G x Y).Adj a b ↔ G.Adj a b := by
  simp [reconnect,spokes_adj,isolate,ha,hb]

theorem initial_degree (G : SimpleGraph (Fin n)) (x : Fin n) :
    G.edgeFinset.card = (isolate G x).edgeFinset.card + G.degree x := by
  have h : G = spokes (isolate G x) x (G.neighborFinset x) := by
    ext a b
    simp only [spokes_adj,mem_neighborFinset,isolate]
    have h₁ := G.adj_comm b x
    have h₂ := G.adj_comm a x
    have h₃ : G.Adj a b → a ≠ b := fun h => h.ne
    grind
  have hh := spokes_card (G := isolate G x) (x := x) (Y := G.neighborFinset x)
    (fun z hz => ⟨((mem_neighborFinset ..).mp hz).ne,fun h => h.2.1 rfl⟩)
  rw [← h, card_neighborFinset_eq_degree] at hh
  exact hh

theorem reconnect_count (hx : x ∉ Y) (G : SimpleGraph (Fin n)) :
    (reconnect G x Y).edgeFinset.card + G.degree x = G.edgeFinset.card + Y.card := by
  have h := spokes_card (G := isolate G x) (x := x) (Y := Y)
    (fun z hz => ⟨fun h => hx (h ▸ hz),fun h => h.2.1 rfl⟩)
  unfold reconnect
  rw [h,initial_degree G x]
  omega

theorem reconnect_pages (hx : x ∉ Y) (ha : a ∈ Y) :
    pages (reconnect G x Y) x a = Y.filter (G.Adj a) := by
  have hn : a ≠ x := fun h => hx (h ▸ ha)
  ext z
  by_cases hz : z = x
  · subst z; simp [hx]
  rw [mem_pages,reconnect_center hx,reconnect_outer hn hz,mem_filter]

theorem support_book {H : SimpleGraph (Fin n)} (h : (supported H).Adj a b) :
    pages (supported H) a b = pages H a b := by
  refine Subset.antisymm (pages_mono (supported_le _)) ?_
  intro z hz
  obtain ⟨ha,hb⟩ := mem_pages.mp hz
  exact mem_pages.mpr ⟨⟨ha,b,mem_pages.mpr ⟨h.1,hb.symm⟩⟩,
    ⟨hb,a,mem_pages.mpr ⟨h.1.symm,ha.symm⟩⟩⟩

theorem reconnect_admissible (hg : Admissible G r) (hy : ChoiceLink G r x Y) :
    Admissible (supported (reconnect G x Y)) (r+1) := by
  intro u v h
  rw [support_book h]
  refine ⟨h.2,?_⟩
  have hc (z) (hz : (reconnect G x Y).Adj x z) :
      (pages (reconnect G x Y) x z).card < r+1 := by
    have he := (reconnect_center hy.1).mp hz
    rw [reconnect_pages hy.1 he]
    exact Nat.lt_succ_iff.mpr (hy.2 z he).2
  by_cases hu : u = x
  · subst u; exact hc v h.1
  by_cases hv : v = x
  · subst v; rw [pages_swap]; exact hc u h.1.symm
  have hs : pages (reconnect G x Y) u v ⊆ insert x (pages G u v) := by
    intro z hz
    by_cases h : z = x
    · exact mem_insert.mpr (.inl h)
    rw [mem_pages,reconnect_outer hu h,reconnect_outer hv h] at hz
    exact mem_insert_of_mem (mem_pages.mpr hz)
  exact ((card_le_card hs).trans (card_insert_le ..)).trans_lt
    (Nat.succ_lt_succ (hg ((reconnect_outer hu hv).mp h.1)).2)

theorem lost_reconnect (hg : Admissible G r) (hy : ChoiceLink G r x Y) :
    (reconnect G x Y).edgeFinset \ (supported (reconnect G x Y)).edgeFinset =
    lostAt G x Y := by
  ext e
  induction e using Sym2.ind with
  | h a b =>
    simp only [Finset.mem_sdiff,mem_edgeFinset,mem_lostAt]
    constructor
    · rintro ⟨h,hh⟩
      have hc (a) (ha : (reconnect G x Y).Adj x a) :
          (supported (reconnect G x Y)).Adj x a := by
        have hmem := (reconnect_center hy.1).mp ha
        exact ⟨ha,by rw [reconnect_pages hy.1 hmem]; exact (hy.2 _ hmem).1⟩
      have ha : a ≠ x := by rintro rfl; exact hh (hc _ h)
      have hb : b ≠ x := by rintro rfl; exact hh (hc _ h.symm).symm
      have he := (reconnect_outer ha hb).mp h
      refine ⟨he,excise_loss hg he ha hb ?_,?_⟩
      · intro he'
        exact hh ⟨h,he'.2.mono (pages_mono fun _ _ ht => Or.inl ht)⟩
      · intro hs
        exact hh ⟨h,x,mem_pages.mpr ⟨((reconnect_center hy.1).mpr hs.1).symm,
          ((reconnect_center hy.1).mpr hs.2).symm⟩⟩
    · rintro ⟨h,hp,hn⟩
      have hx := mem_pages.mp (show x ∈ pages G a b by rw [hp]; simp)
      refine ⟨(reconnect_outer hx.1.ne hx.2.ne).mpr h,?_⟩
      intro hs
      obtain ⟨z,hz⟩ := hs.2
      have he : z = x := by
        by_contra ht
        rw [mem_pages,reconnect_outer hx.1.ne ht,reconnect_outer hx.2.ne ht] at hz
        exact ht (mem_singleton.mp (hp ▸ mem_pages.mpr hz : z ∈ ({x} : Finset _)))
      subst z
      obtain ⟨ha,hb⟩ := mem_pages.mp hz
      exact hn ⟨(reconnect_center hy.1).mp ha.symm,(reconnect_center hy.1).mp hb.symm⟩

theorem exact_reconnect (hg : Admissible G r) (hy : ChoiceLink G r x Y) :
    (supported (reconnect G x Y)).edgeFinset.card + G.degree x + (lostAt G x Y).card =
      G.edgeFinset.card + Y.card := by
  have h := card_sdiff_add_card_eq_card (edgeFinset_mono (supported_le (reconnect G x Y)))
  rw [lost_reconnect hg hy] at h
  have := reconnect_count hy.1 G
  omega

theorem reconnect_gain (hg : Admissible G r) (hy : ChoiceLink G r x Y) :
    G.edgeFinset.card + Y.card < eFunction n (r+1) + G.degree x + (lostAt G x Y).card := by
  rw [← exact_reconnect hg hy]
  exact Nat.add_lt_add_right (Nat.add_lt_add_right (reconnect_admissible hg hy).lt_threshold _) _

end Erdos600.Structural

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

variable {n r k : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n} {Y : Finset (Fin n)}

def BoundedLink (G : SimpleGraph (Fin n)) (r : ℕ) (Y : Finset (Fin n)) : Prop :=
  ∀ a ∈ Y, (Y.filter (G.Adj a)).Nonempty ∧ (Y.filter (G.Adj a)).card ≤ r

theorem shrink_link (hy : BoundedLink G r Y) (x : Fin n) :
    ∃ Z, ChoiceLink G r x Z ∧ Y.card ≤ Z.card + if x ∈ Y then r+1 else 0 := by
  by_cases hx : x ∈ Y
  · simp only [hx, ↓reduceIte]
    let A := Y.erase x
    let Z := A.filter fun a => ∃ b ∈ A, G.Adj a b
    have hz : Z ⊆ Y := (filter_subset ..).trans (erase_subset ..)
    have he : Y ⊆ Z ∪ insert x (Y.filter (G.Adj x)) := by
      intro a ha
      by_cases h : a = x
      · exact mem_union_right _ (mem_insert.mpr (.inl h))
      obtain ⟨b,hb⟩ := (hy a ha).1
      obtain ⟨hb',hab⟩ := mem_filter.mp hb
      by_cases h' : b = x
      · subst b
        exact mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨ha,hab.symm⟩))
      exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨h,ha⟩,b,
        mem_erase.mpr ⟨h',hb'⟩,hab⟩)
    have hc := (card_le_card he).trans (card_union_le ..)
    have ht := card_insert_le x (Y.filter (G.Adj x))
    have hu := (hy x hx).2
    refine ⟨Z,⟨fun h => notMem_erase _ _ (mem_filter.mp h).1,?_⟩,by omega⟩
    intro a ha
    obtain ⟨ha',b,hb,hab⟩ := mem_filter.mp ha
    refine ⟨⟨b,mem_filter.mpr ⟨mem_filter.mpr ⟨hb,a,ha',hab.symm⟩,hab⟩⟩,?_⟩
    exact (card_le_card (filter_subset_filter _ hz)).trans (hy a (hz ha)).2
  exact ⟨Y,⟨hx,hy⟩,by simp [hx]⟩

theorem induced_limit (hg : Admissible G r) (he : G.edgeFinset.card + 1 = eFunction n r)
    (hk : eFunction n (r+1) < eFunction n r+k) (hy : BoundedLink G r Y) :
    n*Y.card ≤ 3*G.edgeFinset.card + n*(k-1) + Y.card*(r+1) := by
  have hh (x : Fin n) : Y.card ≤ G.degree x + (loadAt G x).card +
      (k-1) + if x ∈ Y then r+1 else 0 := by
    obtain ⟨Z,hz,hh⟩ := shrink_link hy x
    have h := reconnect_gain hg hz
    have hle : (lostAt G x Z).card ≤ (loadAt G x).card := card_le_card (filter_subset ..)
    omega
  have hs := sum_le_sum (s := univ) (fun x _ => hh x)
  rw [sum_const,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,
    ← sum_filter,sum_const,filter_mem_eq_inter,univ_inter,card_univ,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,G.sum_degrees_eq_twice_card_edges] at hs
  have := load_sum G
  omega

end Erdos600.Structural

/-! ## Packing independent links from disjoint pieces -/

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

variable {n r k : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)} {x : Fin n}

noncomputable def pieceLink (G : SimpleGraph (Fin n)) (x : Fin n) (U : Finset (Fin n)) :=
  U.filter fun a => G.Adj x a ∧ ∃ b ∈ U, G.Adj x b ∧ G.Adj a b

theorem piece_bounded (hg : Admissible G r) (x : Fin n) (U : Finset (Fin n)) :
    BoundedLink G r (pieceLink G x U) := by
  intro a ha
  obtain ⟨hu,hx,b,hb,hxb,hab⟩ := mem_filter.mp ha
  refine ⟨⟨b,mem_filter.mpr ⟨mem_filter.mpr ⟨hb,hxb,a,hu,hx,hab.symm⟩,hab⟩⟩,?_⟩
  apply le_trans _ (hg hx).2.le
  apply card_le_card
  intro b hb
  obtain ⟨hb,h'⟩ := mem_filter.mp hb
  exact mem_pages.mpr ⟨(mem_filter.mp hb).2.1,h'⟩

variable {ι : Type} {I : Finset ι} {Y : ι → Finset (Fin n)}

def Apart (G : SimpleGraph (Fin n)) (I : Finset ι) (Y : ι → Finset (Fin n)) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ a ∈ Y i, ∀ b ∈ Y j, a ≠ b ∧ ¬ G.Adj a b

theorem Apart.sub {Z : ι → Finset (Fin n)} (h : Apart G I Y) (hz : ∀ i ∈ I, Z i ⊆ Y i) :
    Apart G I Z := fun i hi j hj hne a ha b hb => h i hi j hj hne a (hz _ hi ha) b (hz _ hj hb)

theorem Apart.total (h : Apart G I Y) :
    (I.biUnion Y).card = ∑ i ∈ I, (Y i).card := by
  apply card_biUnion
  intro i hi j hj hne
  exact disjoint_left.mpr fun {x} hx hx' => (h i hi j hj hne x hx x hx').1 rfl

theorem Apart.link (h : Apart G I Y) (hy : ∀ i ∈ I, BoundedLink G r (Y i)) :
    BoundedLink G r (I.biUnion Y) := by
  intro a ha
  obtain ⟨i,hi,ha⟩ := mem_biUnion.mp ha
  have he : (I.biUnion Y).filter (G.Adj a) = (Y i).filter (G.Adj a) := by
    refine Subset.antisymm ?_ (filter_subset_filter _
      (fun z hz => mem_biUnion.mpr ⟨i,hi,hz⟩))
    intro z hz
    obtain ⟨hb,haz⟩ := mem_filter.mp hz
    obtain ⟨j,hj,hz⟩ := mem_biUnion.mp hb
    have hij : i = j := by
      by_contra hn
      exact (h i hi j hj hn a ha z hz).2 haz
    exact mem_filter.mpr ⟨hij ▸ hz,haz⟩
  rw [he]
  exact hy i hi a ha

theorem piece_limit (hg : Admissible G r) (he : G.edgeFinset.card + 1 = eFunction n r)
    (hk : eFunction n (r+1) < eFunction n r+k) (h : Apart G I Y) (u : ι → Fin n) :
    (n-(r+1))*(∑ i ∈ I, (pieceLink G (u i) (Y i)).card) ≤
      3*G.edgeFinset.card + n*(k-1) := by
  let Z i := pieceLink G (u i) (Y i)
  have hz : Apart G I Z := h.sub (fun i _ => filter_subset ..)
  have hu := induced_limit hg he hk (hz.link fun i _ => piece_bounded hg (u i) (Y i))
  rw [hz.total,mul_comm _ (r+1)] at hu
  rw [Nat.sub_mul]
  unfold Z at hu
  omega

end Erdos600.Structural

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

variable {n r k : ℕ} {G : SimpleGraph (Fin n)} {Y : Finset (Fin n)}

noncomputable def privateEdges (G : SimpleGraph (Fin n)) :=
  G.edgeFinset.filter fun e => (book G e).card = 1

theorem private_total (G : SimpleGraph (Fin n)) :
    ∑ x, (loadAt G x).card = (privateEdges G).card := by
  have hd : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (loadAt G) := by
    intro x _ y _ hne
    refine Finset.disjoint_left.mpr ?_
    intro e hx hy
    exact hne (Finset.singleton_injective ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2))
  rw [← card_biUnion hd]
  congr 1
  ext e
  simp [privateEdges,loadAt,card_eq_one]

theorem link_gain (hg : Admissible G r) (hy : BoundedLink G r Y) :
    n*G.edgeFinset.card + (n-(r+1))*Y.card ≤
      n*(eFunction n (r+1)-1) + 2*G.edgeFinset.card + (privateEdges G).card := by
  have hh (x : Fin n) : G.edgeFinset.card + Y.card ≤ (eFunction n (r+1)-1) +
      G.degree x + (loadAt G x).card + if x ∈ Y then r+1 else 0 := by
    obtain ⟨Z,hz,hh⟩ := shrink_link hy x
    have h := reconnect_gain hg hz
    have hle : (lostAt G x Z).card ≤ (loadAt G x).card := card_le_card (filter_subset ..)
    omega
  have hs := sum_le_sum (s := univ) (fun x _ => hh x)
  rw [sum_const,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,
    ← sum_filter,sum_const,filter_mem_eq_inter,univ_inter,card_univ,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,G.sum_degrees_eq_twice_card_edges,
    private_total,mul_comm _ (r+1),mul_add] at hs
  have ht := Nat.mul_le_mul_left n (Nat.le_sub_one_of_lt
    (hg.lt_threshold.trans_le (threshold_mono (Nat.le_succ r))))
  change n*G.edgeFinset.card ≤ n*(eFunction n (r+1)-1) at ht
  rw [Nat.sub_mul]
  omega

theorem link_surplus (hg : Admissible G r) (hy : BoundedLink G r Y)
    (h : 2*G.edgeFinset.card + (privateEdges G).card + n*k ≤ (n-(r+1))*Y.card)
    (hn : 0 < n) :
    G.edgeFinset.card + k < eFunction n (r+1) := by
  have h₁ := link_gain hg hy
  have h₂ : G.edgeFinset.card + k ≤ eFunction n (r+1)-1 := by
    apply Nat.le_of_mul_le_mul_left _ hn
    rw [mul_add]
    omega
  have := threshold_pos n (r+1)
  omega

theorem divergence_of_links (r : ℕ)
    (h : ∀ k : ℕ, ∀ᶠ n in atTop, ∃ G : SimpleGraph (Fin n), Admissible G r ∧
      G.edgeFinset.card + 1 = eFunction n r ∧ ∃ Y, BoundedLink G r Y ∧
      2*G.edgeFinset.card + (privateEdges G).card + n*k ≤ (n-(r+1))*Y.card) :
    Tendsto (fun n ↦ (eFunction n (r+1) : ℝ) - eFunction n r) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨k,hk⟩ := exists_nat_gt b
  filter_upwards [h k,eventually_gt_atTop 0] with n he hn
  obtain ⟨G,hg,he,Y,hy,hc⟩ := he
  have ht := link_surplus hg hy hc hn
  apply hk.le.trans
  rw [le_sub_iff_add_le]
  exact_mod_cast (show k + eFunction n r ≤ eFunction n (r+1) by omega)

end Erdos600.Structural

/-! ## Passing to a nearby order at the same threshold -/

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

variable {n m r : ℕ}

noncomputable def skip (x : Fin (n+1)) (e : Fin n ≃ ↥({x}ᶜ : Finset _)) (a : Fin n) :=
  (e a).val

theorem skip_sum (x : Fin (n+1)) (e : Fin n ≃ ↥({x}ᶜ : Finset _)) (f : Fin (n+1) → ℤ) :
    ∑ a, f (skip x e a) = ∑ a, f a - f x := by
  let F : ↥({x}ᶜ : Finset _) → ℤ := fun t => f t
  change ∑ a, F (e a) = _
  rw [Equiv.sum_comp e F]
  have h := sum_add_sum_compl {x} f
  rw [sum_singleton,← sum_attach ({x}ᶜ : Finset _)] at h
  change f x + ∑ t, F t = _ at h
  omega

theorem remove_isolated {G : SimpleGraph (Fin (n+1))} (hg : Admissible G r)
    {x : Fin (n+1)} (hx : ∀ a, ¬ G.Adj x a) :
    G.edgeFinset.card < eFunction n r := by
  let e : Fin n ≃ ↥({x}ᶜ : Finset _) := Fintype.equivOfCardEq (by simp)
  let H := G.comap (skip x e)
  have hh : Admissible H r := by
    intro a b hab
    let S := pages G (skip x e a) (skip x e b)
    have he : pages H a b = univ.filter (fun z => skip x e z ∈ S) := by
      ext z
      simp [H,comap_adj,S]
    have hn : x ∉ S := fun h => hx _ (mem_pages.mp h).1.symm
    have hc := skip_sum x e (fun y => if y ∈ S then 1 else 0)
    simp only [sum_boole,filter_mem_eq_inter,univ_inter,hn,↓reduceIte] at hc
    rw [he,← card_pos]
    have ha : G.Adj (skip x e a) (skip x e b) := hab
    have h₁ : 0 < S.card := card_pos.mpr (hg ha).1
    have h₂ : S.card < r := (hg ha).2
    omega
  have hm : mass H univ univ = mass G univ univ := by
    have hrow (y : Fin n) : ∑ z, entry H y z = ∑ z, entry G (skip x e y) z := by
      have hz := skip_sum x e (entry G (skip x e y))
      rw [show entry G (skip x e y) x = 0 by simp [entry,G.adj_comm _ x,hx],sub_zero] at hz
      exact hz
    unfold mass
    simp_rw [hrow]
    rw [skip_sum x e (fun y => ∑ z, entry G y z)]
    simp [entry,hx]
  rw [mass_edges,mass_edges] at hm
  have := hh.lt_threshold
  omega

theorem down_step (n r : ℕ) :
    (n+1)*(eFunction (n+1) r-1) ≤
      (n+1)*(eFunction n r-1) + 3*(eFunction (n+1) r-1) := by
  obtain ⟨G,hg,he⟩ := extremizer (n+1) r
  have hi (x : Fin (n+1)) : G.edgeFinset.card ≤
      (eFunction n r-1) + G.degree x + (loadAt G x).card := by
    have h := excise_cost hg x
    have ht := remove_isolated (excise_admissible hg x) (x := x) (fun _ ha => ha.1.2.1 rfl)
    omega
  have hs := sum_le_sum (s := univ) (fun x _ => hi x)
  rw [sum_const,sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul,G.sum_degrees_eq_twice_card_edges] at hs
  rw [← he,Nat.add_sub_cancel]
  have := load_sum G
  omega

end Erdos600.Structural

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

variable {n m r : ℕ}

theorem order_mono (h : n ≤ m) (r : ℕ) : eFunction n r ≤ eFunction m r := by
  obtain ⟨G,hg,he⟩ := extremizer n r
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin n) (β := Fin m) (by simpa using h)
  have ha : Admissible (G.map f) r := by
    intro x y he
    rw [map_adj] at he
    obtain ⟨a,b,hab,rfl,rfl⟩ := he
    have hh : pages (G.map f) (f a) (f b) = (pages G a b).map f := by
      ext z
      rw [mem_pages,Finset.mem_map]
      constructor
      · rintro ⟨h₁,h₂⟩
        obtain ⟨a',z',_,_,rfl⟩ := (map_adj ..).mp h₁
        exact ⟨z',mem_pages.mpr ⟨map_adj_apply.mp h₁,map_adj_apply.mp h₂⟩,rfl⟩
      · rintro ⟨z,h,rfl⟩
        exact ⟨map_adj_apply.mpr (mem_pages.mp h).1,map_adj_apply.mpr (mem_pages.mp h).2⟩
    rw [hh,card_map]
    obtain ⟨z,hz⟩ := (hg hab).1
    exact ⟨⟨f z,Finset.mem_map.mpr ⟨z,hz,rfl⟩⟩,(hg hab).2⟩
  have hc : (G.map f).edgeFinset.card = G.edgeFinset.card := by
    convert! card_edgeFinset_map f G using 2; congr 1; exact Subsingleton.elim _ _
  have hh : (G.map f).edgeFinset.card < eFunction m r := by
    convert! ha.lt_threshold using 2; congr 1; exact Subsingleton.elim _ _
  rw [hc] at hh
  omega

theorem order_width (h : n ≤ m) (r : ℕ) :
    n*eFunction m r ≤ n*eFunction n r + 3*(m-n)*eFunction m r := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h₀ := down_step m r
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub] at h₀
    have hp := threshold_pos (m+1) r
    have hq := threshold_pos m r
    have h₁ : (m+1)*eFunction (m+1) r ≤ (m+1)*eFunction m r + 3*eFunction (m+1) r := by
      have ha := Nat.mul_le_mul_left (m+1) hp
      have hb := Nat.mul_le_mul_left (m+1) hq
      omega
    have h₂ := order_mono (show m ≤ m+1 by omega) r
    have h₃ : n*eFunction (m+1) r ≤ n*eFunction m r + 3*eFunction (m+1) r := by
      have hv := Nat.mul_le_mul_right (eFunction (m+1) r-eFunction m r) (show n ≤ m+1 by omega)
      rw [Nat.mul_sub,Nat.mul_sub] at hv
      omega
    rw [Nat.succ_sub hm,Nat.mul_succ,add_mul]
    have := Nat.mul_le_mul_left (3*(m-n)) h₂
    omega

theorem ratio_persists {δ : ℝ} (hd : 0 < δ) (hn : 0 < n) (hm : n ≤ m)
    (hdist : (m : ℝ) ≤ n + δ/(6*(1+δ))*n)
    (hg : 1+2*δ ≤ (eFunction n (r+1) : ℝ) / eFunction n r) :
    1+δ ≤ (eFunction m (r+1) : ℝ) / eFunction m r := by
  have hp : (0 : ℝ) < eFunction n r := by exact_mod_cast threshold_pos n r
  have hq : (0 : ℝ) < eFunction m r := by exact_mod_cast threshold_pos m r
  rw [le_div_iff₀ hp] at hg
  rw [le_div_iff₀ hq]
  have hw : (n : ℝ)*eFunction m r ≤ n*(eFunction n r : ℝ)+3*((m : ℝ)-n)*eFunction m r := by
    have hh := (Nat.cast_le (α := ℝ)).mpr (order_width hm r)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hm] at hh
    exact hh
  have h₁ : 6*(1+δ)*((m : ℝ)-n) ≤ δ*n := by
    have hh : (m : ℝ)-n ≤ δ/(6*(1+δ))*n := by linarith
    field_simp at hh
    linarith only [hh]
  have h₂ : (eFunction n (r+1) : ℝ) ≤ eFunction m (r+1) := by
    exact_mod_cast order_mono hm (r+1)
  have hl : (0 : ℝ) < n := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ hl
  have hmn : (n : ℝ) ≤ m := by exact_mod_cast hm
  linarith only [mul_le_mul_of_nonneg_right h₁ hq.le,
    mul_le_mul_of_nonneg_left hw (show 0 ≤ 1+2*δ by positivity),
    mul_le_mul_of_nonneg_left (hg.trans h₂) hl.le,
    mul_nonneg hq.le (sub_nonneg.mpr hmn)]

end Erdos600.Structural

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

theorem ratio_obstruction {r : ℕ} (h : ¬ RatioLimit r) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ n in atTop, ∀ m : ℕ, n ≤ m →
      (m : ℝ) ≤ n + δ/(6*(1+δ))*n →
      1+δ ≤ (eFunction m (r+1) : ℝ) / eFunction m r := by
  unfold RatioLimit at h
  rw [Metric.tendsto_nhds] at h
  push Not at h
  obtain ⟨ε,hε,he⟩ := h
  refine ⟨ε/2,half_pos hε,?_⟩
  apply (he.and_eventually (eventually_gt_atTop 0)).mono
  rintro n ⟨hn,hpos⟩ m hm hdist
  apply ratio_persists (half_pos hε) hpos hm hdist
  have hp : (0 : ℝ) < eFunction n r := by exact_mod_cast threshold_pos n r
  have hge : (eFunction n r : ℝ) ≤ eFunction n (r+1) := by
    exact_mod_cast threshold_mono (Nat.le_succ r)
  have hl : 1 ≤ (eFunction n (r+1) : ℝ) / eFunction n r :=
    (le_div_iff₀ hp).mpr (by simpa using hge)
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hl)] at hn
  linarith

end Erdos600.Structural

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

theorem ratio_packing_obstruction {r : ℕ} (h : ¬ RatioLimit r) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n in atTop, ∀ m : ℕ, n ≤ m → (m : ℝ) ≤ n+c*n →
      ∀ G : SimpleGraph (Fin m), Admissible G (r+1) →
        G.edgeFinset.card + 1 = eFunction m (r+1) →
        ∃ P, FullPacking G r P ∧ c*G.edgeFinset.card ≤ (P.card : ℝ) := by
  obtain ⟨δ,hd,hδ⟩ := ratio_obstruction h
  let D := ((2*r+1)^2 : ℕ)
  have hD : 0 < (D : ℝ) := by unfold D; positivity
  let c := min (δ/(6*(1+δ))) (δ/((1+δ)*D))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,hδ.mono ?_⟩
  intro n hn m hm hw G hg he
  have hh := hn m hm (hw.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)) _))
  obtain ⟨P,hP,hbd⟩ := packing_upper hg he
  refine ⟨P,hP,?_⟩
  have hp : (0 : ℝ) < eFunction m r := by exact_mod_cast threshold_pos m r
  rw [le_div_iff₀ hp] at hh
  have hq : (eFunction m (r+1) : ℝ) ≤ eFunction m r + (P.card : ℝ)*D := by
    unfold D; exact_mod_cast hbd
  have he' : (G.edgeFinset.card : ℝ) + 1 = eFunction m (r+1) := by exact_mod_cast he
  apply le_trans (mul_le_mul_of_nonneg_right
    (show c ≤ δ/((1+δ)*D) from min_le_right ..) (by positivity))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hh,mul_le_mul_of_nonneg_left hq (show 0 ≤ 1+δ by positivity),
    congrArg (fun x : ℝ => δ*x) he',hd]

end Erdos600.Structural

open Filter Finset SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

theorem ratio_from_windows (r : ℕ)
    (h : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ∃ m : ℕ, n ≤ m ∧ (m : ℝ) ≤ n+c*n ∧
      ∃ G : SimpleGraph (Fin m), Admissible G (r+1) ∧ G.edgeFinset.card + 1 = eFunction m (r+1) ∧
        ∀ P, FullPacking G r P → (P.card : ℝ) < c*G.edgeFinset.card) :
    Tendsto (fun n ↦ (eFunction n (r+1) : ℝ) / eFunction n r) atTop (𝓝 1) := by
  by_contra ht
  obtain ⟨c,hc,hw⟩ := ratio_packing_obstruction (r := r) ht
  obtain ⟨n,hn,m,hm,hm',G,hg,he,hp⟩ := (hw.and_eventually (h c hc)).exists
  obtain ⟨P,hP,hbd⟩ := hn m hm hm' G hg he
  exact hbd.not_gt (hp P hP)

end Erdos600.Structural

/-! ## Simultaneous replacement with internal edges and shared witnesses -/

open Finset SimpleGraph
open scoped Classical

namespace Erdos600.Structural

variable {n r : ℕ} {G K : SimpleGraph (Fin n)} {D : Finset (Fin n)}
  {Y : Fin n → Finset (Fin n)} {a b : Fin n}

/-- Install K on D, choose the new external neighbors Y, and keep the old graph elsewhere. -/
def batch (G K : SimpleGraph (Fin n)) (D : Finset (Fin n)) (Y : Fin n → Finset (Fin n)) :
    SimpleGraph (Fin n) where
  Adj a b := if a ∈ D then (if b ∈ D then K.Adj a b else b ∈ Y a)
    else (if b ∈ D then a ∈ Y b else G.Adj a b)
  symm := by
    constructor
    intro x y
    split_ifs <;> first | exact fun h => h.symm | exact id
  loopless := by constructor; intro a; split_ifs <;> simp

theorem batch_inside (ha : a ∈ D) (hb : b ∈ D) :
    (batch G K D Y).Adj a b ↔ K.Adj a b := by simp [batch,ha,hb]

theorem batch_outside (ha : a ∉ D) (hb : b ∉ D) :
    (batch G K D Y).Adj a b ↔ G.Adj a b := by simp [batch,ha,hb]

theorem batch_cross (ha : a ∈ D) (hb : b ∉ D) :
    (batch G K D Y).Adj a b ↔ b ∈ Y a := by simp [batch,ha,hb]

noncomputable def assigned (D : Finset (Fin n)) (Y : Fin n → Finset (Fin n)) (b : Fin n) :=
  D.filter fun x => b ∈ Y x

noncomputable def outerCount (G : SimpleGraph (Fin n)) (D : Finset (Fin n))
    (Y : Fin n → Finset (Fin n)) (a b : Fin n) :=
  (pages G a b \ D).card + (assigned D Y a ∩ assigned D Y b).card

theorem outer_pages (ha : a ∉ D) (hb : b ∉ D) :
    (pages (batch G K D Y) a b).card = outerCount G D Y a b := by
  have he : pages (batch G K D Y) a b =
      pages G a b \ D ∪ (assigned D Y a ∩ assigned D Y b) := by
    ext z
    by_cases hz : z ∈ D
    · simp [assigned,mem_pages,batch,ha,hb,hz]
    · simp [assigned,mem_pages,batch,ha,hb,hz]
  unfold outerCount
  rw [he,card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun z hz ht =>
    (Finset.mem_sdiff.mp hz).2 (mem_filter.mp (mem_inter.mp ht).1).1

theorem inner_pages (ha : a ∈ D) (hb : b ∈ D) (hy : ∀ x ∈ D, Disjoint D (Y x)) :
    (pages (batch G K D Y) a b).card = (pages K a b ∩ D).card + (Y a ∩ Y b).card := by
  have he : pages (batch G K D Y) a b = (pages K a b ∩ D) ∪ (Y a ∩ Y b) := by
    ext z
    by_cases hz : z ∈ D
    · simp [mem_pages,batch,ha,hb,hz,Finset.disjoint_left.mp (hy a ha) hz]
    · simp [mem_pages,batch,ha,hb,hz]
  rw [he,card_union_of_disjoint]
  exact (hy a ha).mono inter_subset_right inter_subset_left

theorem cross_pages (ha : a ∈ D) (hb : b ∉ D) (hy : ∀ x ∈ D, Disjoint D (Y x)) :
    (pages (batch G K D Y) a b).card =
      ((assigned D Y b).filter (K.Adj a)).card + ((Y a).filter (G.Adj b)).card := by
  have he : pages (batch G K D Y) a b =
      (assigned D Y b).filter (K.Adj a) ∪ (Y a).filter (G.Adj b) := by
    ext z
    by_cases hz : z ∈ D
    · simp [assigned,mem_pages,batch,ha,hb,hz,Finset.disjoint_left.mp (hy a ha) hz,and_comm]
    · simp [assigned,mem_pages,batch,ha,hb,hz]
  rw [he,card_union_of_disjoint]
  exact (hy a ha).mono ((filter_subset ..).trans (filter_subset ..)) (filter_subset ..)

end Erdos600.Structural

open Finset SimpleGraph
open scoped Classical

namespace Erdos600.Structural

variable {n r : ℕ} {G K : SimpleGraph (Fin n)} {D : Finset (Fin n)}
  {Y : Fin n → Finset (Fin n)} {a b : Fin n}

structure Plan (G K : SimpleGraph (Fin n)) (D : Finset (Fin n)) (Y : Fin n → Finset (Fin n))
    (r : ℕ) : Prop where
  external : ∀ x ∈ D, Disjoint D (Y x)
  inner : ∀ x ∈ D, ∀ y ∈ D, K.Adj x y →
    (pages K x y ∩ D).card + (Y x ∩ Y y).card ∈ Icc 1 r
  cross : ∀ x ∈ D, ∀ y ∈ Y x,
    ((assigned D Y y).filter (K.Adj x)).card + ((Y x).filter (G.Adj y)).card ∈ Icc 1 r
  outer : ∀ x ∉ D, ∀ y ∉ D, G.Adj x y → outerCount G D Y x y ≤ r

theorem Plan.center (h : Plan G K D Y r) (ha : a ∈ D) (hab : (batch G K D Y).Adj a b) :
    (pages (batch G K D Y) a b).card ∈ Icc 1 r := by
  by_cases hb : b ∈ D
  · rw [inner_pages ha hb h.external]
    exact h.inner _ ha _ hb ((batch_inside ha hb).mp hab)
  rw [cross_pages ha hb h.external]
  exact h.cross _ ha _ ((batch_cross ha hb).mp hab)

theorem Plan.valid (h : Plan G K D Y r) :
    Admissible (supported (batch G K D Y)) (r+1) := by
  intro a b hab
  rw [support_book hab]
  refine ⟨hab.2,Nat.lt_succ_iff.mpr ?_⟩
  by_cases ha : a ∈ D
  · exact (mem_Icc.mp (h.center ha hab.1)).2
  by_cases hb : b ∈ D
  · rw [pages_swap]
    exact (mem_Icc.mp (h.center hb hab.1.symm)).2
  rw [outer_pages ha hb]
  exact h.outer a ha b hb ((batch_outside ha hb).mp hab.1)

noncomputable def vacant (G : SimpleGraph (Fin n)) (D : Finset (Fin n))
    (Y : Fin n → Finset (Fin n)) :=
  G.edgeFinset.filter fun e => Disjoint D e.toFinset ∧ book G e ⊆ D ∧
    ∀ x ∈ D, ¬ e.toFinset ⊆ Y x

theorem vacancy_iff : s(a,b) ∈ vacant G D Y ↔
    G.Adj a b ∧ a ∉ D ∧ b ∉ D ∧ outerCount G D Y a b = 0 := by
  have he : (assigned D Y a ∩ assigned D Y b) = ∅ ↔ ∀ x ∈ D, ¬ (a ∈ Y x ∧ b ∈ Y x) := by
    simp only [← not_nonempty_iff_eq_empty,Finset.Nonempty,mem_inter,assigned,mem_filter]
    grind
  simp only [vacant,mem_filter,mem_edgeFinset,book_pair,Sym2.toFinset_mk_eq,
    disjoint_insert_right,disjoint_singleton_right,insert_subset_iff,singleton_subset_iff,
    outerCount,Nat.add_eq_zero_iff,card_eq_zero,sdiff_eq_empty_iff_subset,he,and_assoc]
  rfl

theorem Plan.exact_loss (h : Plan G K D Y r) :
    (batch G K D Y).edgeFinset \ (supported (batch G K D Y)).edgeFinset = vacant G D Y := by
  ext e
  induction e using Sym2.ind with
  | h a b =>
    simp only [Finset.mem_sdiff,mem_edgeFinset,vacancy_iff]
    have hc (x y) (hx : x ∈ D) (he : (batch G K D Y).Adj x y) :
        (supported (batch G K D Y)).Adj x y :=
      ⟨he,card_pos.mp (mem_Icc.mp (h.center hx he)).1⟩
    constructor
    · rintro ⟨hab,hn⟩
      have ha : a ∉ D := fun h => hn (hc _ _ h hab)
      have hb : b ∉ D := fun h => hn (hc _ _ h hab.symm).symm
      refine ⟨(batch_outside ha hb).mp hab,ha,hb,?_⟩
      rw [← outer_pages (K := K) ha hb]
      exact Nat.eq_zero_of_not_pos fun h => hn ⟨hab,card_pos.mp h⟩
    · rintro ⟨hab,ha,hb,hc⟩
      rw [← outer_pages (K := K) ha hb] at hc
      exact ⟨(batch_outside ha hb).mpr hab,fun he => (card_pos.mpr he.2).ne' hc⟩

end Erdos600.Structural

open Finset SimpleGraph
open scoped Classical

namespace Erdos600.Structural

variable {n r k : ℕ} {G K : SimpleGraph (Fin n)} {D : Finset (Fin n)}
  {Y : Fin n → Finset (Fin n)}

theorem center_balance (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) :
    2 * (G.edgeFinset.card : ℤ) + mass G D D =
      mass G Dᶜ Dᶜ + 2 * mass G D univ := by
  have h := mass_partition G Dᶜ
  rw [compl_compl,mass_edges] at h
  have hb : mass G D D + mass G Dᶜ D = mass G univ D := sum_add_sum_compl D _
  rw [mass_swap G univ,mass_swap G Dᶜ] at hb
  omega

theorem Plan.balance (h : Plan G K D Y r) :
    2 * ((supported (batch G K D Y)).edgeFinset.card : ℤ) +
      2 * (vacant G D Y).card + 2 * mass G D univ =
    2 * (G.edgeFinset.card : ℤ) + mass G D D +
      mass K D D + 2 * ∑ x ∈ D, ((Y x).card : ℤ) := by
  let H := batch G K D Y
  have hi : mass H D D = mass K D D := by
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    exact if_congr (batch_inside hx hy) rfl rfl
  have ho : mass H Dᶜ Dᶜ = mass G Dᶜ Dᶜ := by
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    exact if_congr (batch_outside (mem_compl.mp hx) (mem_compl.mp hy)) rfl rfl
  have hc : mass H D Dᶜ = ∑ x ∈ D, ((Y x).card : ℤ) := by
    apply sum_congr rfl
    intro x hx
    have hz : Dᶜ.filter (H.Adj x) = Y x := by
      ext z
      by_cases hzd : z ∈ D
      · simp [hzd,Finset.disjoint_left.mp (h.external x hx) hzd]
      simp [hzd,H,batch_cross hx hzd]
    simp only [entry,sum_boole,hz]
  have hs : mass H D D + mass H Dᶜ D = mass H univ D := sum_add_sum_compl D _
  rw [mass_swap H univ,mass_swap H Dᶜ,hi,hc] at hs
  have hm := center_balance H D
  rw [hi,ho] at hm
  have he := card_sdiff_add_card_eq_card (edgeFinset_mono (supported_le (batch G K D Y)))
  rw [h.exact_loss] at he
  have := center_balance G D
  change (vacant G D Y).card + (supported H).edgeFinset.card = H.edgeFinset.card at he
  change 2 * ((supported H).edgeFinset.card : ℤ) + _ + _ = _
  omega

theorem Plan.gain (h : Plan G K D Y r)
    (hs : 2 * ((vacant G D Y).card + mass G D univ + k) ≤ mass K D D + mass G D D +
      2 * ∑ x ∈ D, ((Y x).card : ℤ)) :
    G.edgeFinset.card + k < eFunction n (r+1) := by
  have := h.valid.lt_threshold
  have := h.balance
  omega

end Erdos600.Structural

/-! ## Transversals of triples

The 3-uniform Chvátal–McDiarmid–Tuza inequality. Delete a point covering many
triples, then use a maximum matching of pairs of triples in the regular case. -/

open Finset
open scoped Classical

namespace Erdos600.Structural

variable {α β : Type} {A : Finset α} {B : Finset β} {f : α → Finset β}

noncomputable def links (A : Finset α) (f : α → Finset β) (y : β) :=
  A.filter fun x => y ∈ f x

@[simp] theorem mem_links {x : α} {y : β} : x ∈ links A f y ↔ x ∈ A ∧ y ∈ f x :=
  mem_filter

theorem sides_sum (h : ∀ x ∈ A, f x ⊆ B) :
    ∑ x ∈ A, (f x).card = ∑ y ∈ B, (links A f y).card := by
  have he (x) (hx : x ∈ A) : (f x).card = ∑ y ∈ B, if y ∈ f x then 1 else 0 := by
    simp [inter_eq_right.mpr (h x hx)]
  rw [sum_congr rfl he,sum_comm]
  simp [links]

theorem sides_count {p q : ℕ} (h : ∀ x ∈ A, f x ⊆ B)
    (hp : ∀ x ∈ A, (f x).card = p) (hq : ∀ y ∈ B, (links A f y).card = q) :
    A.card * p = B.card * q := by
  have hh := sides_sum h
  rw [sum_congr rfl hp,sum_congr rfl hq,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hh
  exact hh

theorem pair_pack (A : Finset α) (f : α → Finset β) :
    ∃ M ⊆ A, (↑M : Set α).PairwiseDisjoint f ∧
      ∀ N ⊆ A, (↑N : Set α).PairwiseDisjoint f → N.card ≤ M.card := by
  let L := A.powerset.filter fun (M : Finset α) => (↑M : Set α).PairwiseDisjoint f
  obtain ⟨M,hM,hm⟩ := exists_max_image L Finset.card (show L.Nonempty from ⟨∅,by simp [L]⟩)
  obtain ⟨hs,hd⟩ := mem_filter.mp hM
  exact ⟨M,mem_powerset.mp hs,hd,fun N hn hq => hm N (mem_filter.mpr ⟨mem_powerset.mpr hn,hq⟩)⟩

theorem pack_insert {M : Finset α} (hd : (↑M : Set α).PairwiseDisjoint f)
    {x : α} (hx : ∀ z ∈ M, Disjoint (f x) (f z)) :
    (↑(insert x M) : Set α).PairwiseDisjoint f := by
  intro a ha b hb hn
  have ha₀ := mem_insert.mp ha
  have hb₀ := mem_insert.mp hb
  rcases ha₀ with h | ha' <;> rcases hb₀ with h' | hb'
  · exact (hn (h.trans h'.symm)).elim
  · exact h.symm ▸ hx b hb'
  · exact h'.symm ▸ (hx a ha').symm
  · exact hd ha' hb' hn

def LargestPack (A M : Finset α) (f : α → Finset β) :=
  M ⊆ A ∧ (↑M : Set α).PairwiseDisjoint f ∧
    ∀ N ⊆ A, (↑N : Set α).PairwiseDisjoint f → N.card ≤ M.card

theorem pack_one {M : Finset α} (h : LargestPack A M f) {x : α} (hx : x ∈ A)
    (hn : x ∉ M) : ∃ z ∈ M, ¬ Disjoint (f x) (f z) := by
  by_contra! hh
  have ht := h.2.2 _ (insert_subset hx h.1) (pack_insert h.2.1 hh)
  rw [card_insert_of_notMem hn] at ht
  omega

theorem pack_two {M : Finset α} (h : LargestPack A M f) {z : α} (hz : z ∈ M)
    {x y : α} (hx : x ∈ A) (hy : y ∈ A) (hnx : x ∉ M) (hny : y ∉ M)
    (hne : x ≠ y) (h₁ : ∀ w ∈ M, w ≠ z → Disjoint (f x) (f w))
    (h₂ : ∀ w ∈ M, w ≠ z → Disjoint (f y) (f w)) :
    ¬ Disjoint (f x) (f y) := by
  intro hd
  have hi : (↑(M.erase z) : Set α).PairwiseDisjoint f := by
    intro a ha b hb he
    exact h.2.1 (mem_erase.mp ha).2 (mem_erase.mp hb).2 he
  have hh := pack_insert hi (x := y) fun a ha =>
    h₂ a (mem_erase.mp ha).2 (mem_erase.mp ha).1
  have hj := pack_insert hh (x := x) (by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hd
    exact h₁ a (mem_erase.mp ha).2 (mem_erase.mp ha).1)
  have hc := h.2.2 _ (insert_subset hx (insert_subset hy ((erase_subset ..).trans h.1))) hj
  rw [card_insert_of_notMem (by simp [hne,hnx]),card_insert_of_notMem (by simp [hny]),
    card_erase_of_mem hz] at hc
  have := card_pos.mpr (show M.Nonempty from ⟨z,hz⟩)
  omega

end Erdos600.Structural

open Finset
open scoped Classical

namespace Erdos600.Structural

variable {α β : Type} {A : Finset α} {B : Finset β} {f : α → Finset β}

theorem pairs_outside {x z : α} (hp : (f x).card = 2)
    (hi : ¬ Disjoint (f x) (f z)) (hne : f x ≠ f z) (hz : (f z).card = 2) :
    ∃ a ∈ f z, ∃ c ∉ f z, f x = {a,c} := by
  obtain ⟨a,ha,hza⟩ := Finset.not_disjoint_iff.mp hi
  obtain ⟨u,v,hn,hv⟩ := card_eq_two.mp hp
  have hh : ∃ c, f x = {a,c} := by
    rw [hv] at ha
    rcases mem_insert.mp ha with rfl | h
    · exact ⟨v,hv⟩
    rw [mem_singleton] at h
    exact ⟨u,by rw [h,hv,pair_comm]⟩
  obtain ⟨c,hc⟩ := hh
  refine ⟨a,hza,c,?_,hc⟩
  intro he
  exact hne (eq_of_subset_of_card_le (by rw [hc]; exact insert_subset hza (singleton_subset_iff.mpr he)) (by omega))

theorem cluster_bound (hp : ∀ x ∈ A, (f x).card = 2)
    (hd : ∀ y, (links A f y).card ≤ 3) (hu : Set.InjOn f A)
    {z : α} (hz : z ∈ A) {P : Finset α} (hs : P ⊆ A) (hn : z ∉ P)
    (hi : ∀ x ∈ P, ¬ Disjoint (f x) (f z))
    (hj : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ¬ Disjoint (f x) (f y)) :
    P.card ≤ 2 := by
  have hh (x) (hx : x ∈ P) : ∃ a ∈ f z, ∃ c ∉ f z, f x = {a,c} :=
    pairs_outside (hp _ (hs hx)) (hi x hx) (fun h => hn (hu (hs hx) hz h ▸ hx)) (hp _ hz)
  by_cases he : ∃ a ∈ f z, ∀ x ∈ P, a ∈ f x
  · obtain ⟨a,ha,h⟩ := he
    have hu : insert z P ⊆ links A f a := insert_subset (mem_links.mpr ⟨hz,ha⟩)
      fun x hx => mem_links.mpr ⟨hs hx,h x hx⟩
    have := (card_le_card hu).trans (hd a)
    rw [card_insert_of_notMem hn] at this
    omega
  by_cases hp₀ : P.Nonempty
  · obtain ⟨x,hx⟩ := hp₀
    obtain ⟨a,ha,c,hc,hx'⟩ := hh x hx
    push Not at he
    obtain ⟨y,hy,hya⟩ := he a ha
    obtain ⟨b,hb,d,hd,hy'⟩ := hh y hy
    have hn : x ≠ y := by rintro rfl; simp [hx'] at hya
    obtain ⟨w,hw,hw'⟩ := Finset.not_disjoint_iff.mp (hj x hx y hy hn)
    have hcd : c = d := by
      rw [hx'] at hw
      rw [hy'] at hw' hya
      simp only [mem_insert,mem_singleton] at hw hw' hya
      grind
    subst d
    have hall (u) (hu : u ∈ P) : f u = f x ∨ f u = f y := by
      by_cases h : u = x
      · exact Or.inl (congrArg f h)
      by_cases h' : u = y
      · exact Or.inr (congrArg f h')
      obtain ⟨e,he,t,ht,hu'⟩ := hh u hu
      obtain ⟨w₁,hw₁,hw₁'⟩ := Finset.not_disjoint_iff.mp (hj u hu x hx h)
      obtain ⟨w₂,hw₂,hw₂'⟩ := Finset.not_disjoint_iff.mp (hj u hu y hy h')
      have hne : a ≠ b := by rintro rfl; simp [hy'] at hya
      have hpair : f z = {a,b} := (eq_of_subset_of_card_le
        (show ({a,b} : Finset β) ⊆ f z by exact insert_subset ha (singleton_subset_iff.mpr hb)) (by rw [hp z hz,card_pair hne])).symm
      rw [hpair] at he ht hc
      simp only [hu',hx',hy',mem_insert,mem_singleton] at hw₁ hw₁' hw₂ hw₂' he ht hc ⊢
      grind
    have hsub : P ⊆ {x,y} := by
      intro u hu'
      rcases hall u hu' with h | h
      · exact mem_insert.mpr (.inl (hu (hs hu') (hs hx) h))
      exact mem_insert.mpr (.inr (mem_singleton.mpr (hu (hs hu') (hs hy) h)))
    exact (card_le_card hsub).trans (by rw [card_pair hn])
  simp [not_nonempty_iff_eq_empty.mp hp₀]

end Erdos600.Structural

open Finset
open scoped Classical

namespace Erdos600.Structural

variable {α β : Type} {A : Finset α} {B : Finset β} {f : α → Finset β}

noncomputable def zonePairs (A M : Finset α) (f : α → Finset β) (z : α) :=
  A.filter fun x => x ∉ M ∧ (∀ w ∈ M, w ≠ z → Disjoint (f x) (f w))

theorem regular_cover (hs : ∀ x ∈ A, f x ⊆ B)
    (hp : ∀ x ∈ A, (f x).card = 2) (hq : ∀ y ∈ B, (links A f y).card = 3)
    (hu : Set.InjOn f A) :
    ∃ C ⊆ A, B ⊆ C.biUnion f ∧ 4*C.card ≤ A.card + B.card := by
  obtain ⟨M,hm,hd,hmax⟩ := pair_pack A f
  have hM : LargestPack A M f := ⟨hm,hd,hmax⟩
  let U := B \ M.biUnion f
  have h₀ (y) (hy : y ∈ U) (x) (hx : x ∈ M) : y ∉ f x :=
    fun h => (Finset.mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨x,hx,h⟩)
  have hc : U.biUnion (links A f) ⊆ M.biUnion (zonePairs A M f) := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hx
    obtain ⟨hx',hy'⟩ := mem_links.mp hxy
    have hn : x ∉ M := fun h => h₀ y hy x h hy'
    obtain ⟨z,hz,hxz⟩ := pack_one hM hx' hn
    refine mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hx',hn,?_⟩⟩
    intro w hw hne
    obtain ⟨b,hb,hb'⟩ := Finset.not_disjoint_iff.mp hxz
    have hby : b ≠ y := by rintro rfl; exact h₀ _ hy _ hz hb'
    have he : f x = {y,b} := (eq_of_subset_of_card_le
      (show ({y,b} : Finset β) ⊆ f x by exact insert_subset hy' (singleton_subset_iff.mpr hb))
      (by rw [hp x hx',card_pair hby.symm])).symm
    rw [he,disjoint_insert_left,disjoint_singleton_left]
    exact ⟨h₀ y hy w hw,fun h => Finset.disjoint_left.mp (hd hw hz hne) h hb'⟩
  have hL : (↑U : Set β).PairwiseDisjoint (links A f) := by
    intro y hy z hz hne
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨hx₀,hxy⟩ := mem_links.mp hx
    obtain ⟨_,hxz⟩ := mem_links.mp hx'
    have hn : x ∉ M := fun h => h₀ y hy _ h hxy
    obtain ⟨a,ha,hh⟩ := pack_one hM hx₀ hn
    have he : f x = {y,z} := (eq_of_subset_of_card_le
      (show ({y,z} : Finset β) ⊆ f x by exact insert_subset hxy (singleton_subset_iff.mpr hxz))
      (by rw [hp x hx₀,card_pair hne])).symm
    exact hh (by rw [he,disjoint_insert_left,disjoint_singleton_left]
                 exact ⟨h₀ y hy a ha,h₀ z hz a ha⟩)
  have hq' (y) : (links A f y).card ≤ 3 := by
    by_cases h : y ∈ B
    · exact (hq y h).le
    have h₁ : links A f y = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun x hx =>
        h (hs x (mem_links.mp hx).1 (mem_links.mp hx).2)
    simp [h₁]
  have hw : (M.biUnion (zonePairs A M f)).card ≤ M.card * 2 := by
    apply union_bound
    intro z hz
    refine cluster_bound hp hq' hu (hm hz) (filter_subset ..) ?_ ?_ ?_
    · simp [zonePairs,hz]
    · intro x hx
      obtain ⟨hx,hn,hh⟩ := mem_filter.mp hx
      obtain ⟨w,hw,h⟩ := pack_one hM hx hn
      by_cases he : w = z
      · exact he ▸ h
      exact (h (hh w hw he)).elim
    · intro x hx y hy hn
      obtain ⟨hx,hnx,h₁⟩ := mem_filter.mp hx
      obtain ⟨hy,hny,h₂⟩ := mem_filter.mp hy
      exact pack_two hM hz hx hy hnx hny hn h₁ h₂
  have hu₀ := (card_le_card hc).trans hw
  rw [card_biUnion hL,sum_congr rfl (fun y hy => hq y (Finset.mem_sdiff.mp hy).1),
    sum_const,smul_eq_mul] at hu₀
  have hm₀ := card_sdiff_add_card_eq_card
    (show M.biUnion f ⊆ B from biUnion_subset.mpr fun x hx => hs x (hm hx))
  rw [card_biUnion hd,sum_congr rfl (fun x hx => hp x (hm hx)),sum_const,smul_eq_mul] at hm₀
  change U.card + M.card * 2 = B.card at hm₀
  have hex (y : β) (hy : y ∈ U) : ∃ x ∈ A, y ∈ f x := by
    have h := hq y (Finset.mem_sdiff.mp hy).1
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (links A f y).card by omega)
    exact ⟨x,mem_links.mp hx⟩
  choose g hg using hex
  refine ⟨M ∪ U.attach.image (fun z => g z.val z.property),union_subset hm ?_,?_,?_⟩
  · intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact (hg z.val z.property).1
  · intro y hy
    by_cases h : y ∈ M.biUnion f
    · obtain ⟨x,hx,hxy⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨_,mem_union_left _ hx,hxy⟩
    have hy' : y ∈ U := Finset.mem_sdiff.mpr ⟨hy,h⟩
    exact mem_biUnion.mpr ⟨_,mem_union_right _ (mem_image.mpr
      ⟨⟨y,hy'⟩,mem_attach ..,rfl⟩),(hg y hy').2⟩
  · have hh := (card_union_le M (U.attach.image (fun z => g z.val z.property))).trans
      (Nat.add_le_add_left card_image_le _)
    rw [card_attach] at hh
    have ht := sides_count hs hp hq
    change U.card * 3 ≤ M.card * 2 at hu₀
    omega

end Erdos600.Structural

open Finset
open scoped Classical

namespace Erdos600.Structural

variable {α β : Type} {A : Finset α} {B : Finset β} {f : α → Finset β}

noncomputable def redundant (A : Finset α) (f : α → Finset β) (x : α) :=
  A.filter fun z => f z ⊆ f x

theorem cover_rigid (hs : ∀ x ∈ A, f x ⊆ B)
    (hq : ∀ y ∈ B, (links A f y).card = 3)
    (hn : ∀ x ∈ A, (f x).Nonempty)
    (h : ∀ x ∈ A, (f x).card + (redundant A f x).card < 4) :
    (∀ x ∈ A, (f x).card = 2) ∧ Set.InjOn f A := by
  have hh (x) (hx : x ∈ A) : x ∈ redundant A f x := mem_filter.mpr ⟨hx,Subset.rfl⟩
  have ht (x) (hx : x ∈ A) (y) (hy : y ∈ A) (hne : x ≠ y) (hyx : f y ⊆ f x) :
      (f x).card ≤ 1 := by
    have hu : ({x,y} : Finset α) ⊆ redundant A f x := by
      exact insert_subset (hh x hx) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hy,hyx⟩))
    have hh := card_le_card hu
    rw [card_pair hne] at hh
    have := h x hx
    omega
  have hp (x) (hx : x ∈ A) : (f x).card = 2 := by
    have h₁ := card_pos.mpr (hn x hx)
    have h₂ := card_pos.mpr (show (redundant A f x).Nonempty from ⟨x,hh x hx⟩)
    have h₃ := h x hx
    by_contra he
    obtain ⟨b,hb⟩ := card_eq_one.mp (show (f x).card = 1 by omega)
    have hle : links A f b ⊆ redundant A f x := by
      intro z hz
      obtain ⟨hz,hb'⟩ := mem_links.mp hz
      have hh : f x ⊆ f z := by rw [hb]; exact singleton_subset_iff.mpr hb'
      by_cases he : z = x
      · exact mem_filter.mpr ⟨hz,he ▸ Subset.rfl⟩
      exact mem_filter.mpr ⟨hz,(eq_of_subset_of_card_le hh
        ((ht z hz x hx he hh).trans (by omega))).symm.subset⟩
    have hh' := card_le_card hle
    rw [hq b (hs x hx (by simp [hb]))] at hh'
    omega
  refine ⟨hp,?_⟩
  intro x hx y hy he
  by_contra hne
  have := ht x hx y hy hne he.symm.subset
  rw [hp x hx] at this
  omega

theorem triple_cover (A : Finset α) (B : Finset β) (f : α → Finset β)
    (hs : ∀ x ∈ A, f x ⊆ B) (hq : ∀ y ∈ B, (links A f y).card = 3) :
    ∃ C ⊆ A, B ⊆ C.biUnion f ∧ 4*C.card ≤ A.card + B.card := by
  induction A using Finset.strongInductionOn generalizing B f with
  | _ A ih =>
    by_cases hn : ∀ x ∈ A, (f x).Nonempty
    · by_cases h : ∀ x ∈ A, (f x).card + (redundant A f x).card < 4
      · obtain ⟨hp,hu⟩ := cover_rigid hs hq hn h
        exact regular_cover hs hp hq hu
      push Not at h
      obtain ⟨x,hx,hx'⟩ := h
      let F := redundant A f x
      have hxF : x ∈ F := mem_filter.mpr ⟨hx,Subset.rfl⟩
      have hs' : A \ F ⊂ A := ⟨sdiff_subset,fun h => (Finset.mem_sdiff.mp (h hx)).2 hxF⟩
      let g := fun z => f z \ f x
      have hg (z) (hz : z ∈ A \ F) : g z ⊆ B \ f x :=
        sdiff_subset_sdiff (hs z (Finset.mem_sdiff.mp hz).1) Subset.rfl
      have he (y) (hy : y ∈ B \ f x) : links (A \ F) g y = links A f y := by
        ext z
        simp only [mem_links,Finset.mem_sdiff,g]
        have hy' := (Finset.mem_sdiff.mp hy).2
        have hno : y ∈ f z → z ∉ F := fun h hz => hy' ((mem_filter.mp hz).2 h)
        grind
      obtain ⟨C,hC,hb,hc⟩ := ih _ hs' (B \ f x) g hg (by
        intro y hy; rw [he y hy,hq _ (Finset.mem_sdiff.mp hy).1])
      refine ⟨insert x C,insert_subset hx (hC.trans sdiff_subset),?_,?_⟩
      · intro y hy
        by_cases he : y ∈ f x
        · exact mem_biUnion.mpr ⟨x,mem_insert_self ..,he⟩
        obtain ⟨z,hz,hzy⟩ := mem_biUnion.mp (hb (Finset.mem_sdiff.mpr ⟨hy,he⟩))
        exact mem_biUnion.mpr ⟨z,mem_insert_of_mem hz,(Finset.mem_sdiff.mp hzy).1⟩
      have := card_sdiff_add_card_eq_card (hs x hx)
      have := card_sdiff_add_card_eq_card (show F ⊆ A from filter_subset ..)
      have := card_insert_le x C
      change 4 ≤ (f x).card + F.card at hx'
      omega
    push Not at hn
    obtain ⟨x,hx,he⟩ := hn
    have hq' (y) (hy : y ∈ B) : (links (A.erase x) f y).card = 3 := by
      have hh : links (A.erase x) f y = links A f y := by
        ext z
        have hne : y ∈ f z → z ≠ x := by rintro h rfl; simp [he] at h
        simp only [mem_links,mem_erase]
        grind
      rw [hh,hq y hy]
    obtain ⟨C,hC,hb,hc⟩ := ih _ (erase_ssubset hx) B f
      (fun z hz => hs z (mem_erase.mp hz).2) hq'
    exact ⟨C,hC.trans (erase_subset ..),hb,hc.trans
      (Nat.add_le_add_right (card_le_card (erase_subset ..)) _)⟩

end Erdos600.Structural

/-! ## An independent set meeting each open neighborhood at most twice -/

open Finset SimpleGraph
open scoped Classical

namespace Erdos600.Structural

variable {α : Type} [Fintype α] {H : SimpleGraph α} {I : Finset α} {x y : α}

noncomputable def nbr (H : SimpleGraph α) (I : Finset α) (x : α) := I.filter (H.Adj x)

omit [Fintype α] in
@[simp] theorem mem_nbr : y ∈ nbr H I x ↔ y ∈ I ∧ H.Adj x y := mem_filter

omit [Fintype α] in
theorem nbr_mono {J : Finset α} (h : I ⊆ J) (H : SimpleGraph α) (x : α) :
    nbr H I x ⊆ nbr H J x := filter_subset_filter _ h

theorem nbr_split (H : SimpleGraph α) (I : Finset α) (x : α) :
    (nbr H I x).card + (nbr H Iᶜ x).card = (nbr H univ x).card := by
  have hh : Disjoint (nbr H I x) (nbr H Iᶜ x) :=
    disjoint_compl_right.mono (filter_subset ..) (filter_subset ..)
  rw [← card_union_of_disjoint hh]
  congr 1
  ext z
  simp only [mem_union,mem_nbr,mem_univ,mem_compl]
  tauto

omit [Fintype α] in
theorem nbr_sum (H : SimpleGraph α) (I J : Finset α) :
    ∑ x ∈ I, (nbr H J x).card = ∑ y ∈ J, (nbr H I y).card := by
  have hc (S : Finset α) (x : α) :
      (nbr H S x).card = ∑ y ∈ S, if H.Adj x y then 1 else 0 := by simp [nbr]
  simp_rw [hc]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => if_congr (H.adj_comm ..) rfl rfl

def Free (H : SimpleGraph α) (I : Finset α) :=
  ∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj x y

noncomputable def crowded (H : SimpleGraph α) (I : Finset α) :=
  univ.filter fun x => 3 ≤ (nbr H I x).card

noncomputable def lonely (H : SimpleGraph α) (I : Finset α) :=
  univ.filter fun x => (nbr H I x).card = 1

noncomputable def active (H : SimpleGraph α) (I : Finset α) :=
  I.filter fun x => (nbr H (crowded H I) x).Nonempty

noncomputable def penalty (H : SimpleGraph α) (I : Finset α) :=
  (∑ x ∈ I, (nbr H univ x).card) + (crowded H I).card

structure Optimal (H : SimpleGraph α) (I : Finset α) : Prop where
  free : Free H I
  size : ∀ J, Free H J → J.card ≤ I.card
  score : ∀ J, Free H J → J.card = I.card → penalty H I ≤ penalty H J

theorem optimal_exists (H : SimpleGraph α) : ∃ I, Optimal H I := by
  let L := (univ : Finset (Finset α)).filter (Free H)
  have he : ∅ ∈ L := by simp [L,Free]
  obtain ⟨I,hi,hm⟩ := exists_max_image L Finset.card ⟨_,he⟩
  let K := L.filter fun J => J.card = I.card
  obtain ⟨J,hj,hp⟩ := exists_min_image K (penalty H) (show K.Nonempty from
    ⟨I,mem_filter.mpr ⟨hi,rfl⟩⟩)
  obtain ⟨hl,hh⟩ := mem_filter.mp hj
  refine ⟨J,(mem_filter.mp hl).2,?_,?_⟩
  · intro X hx
    rw [hh]
    exact hm X (mem_filter.mpr ⟨mem_univ _,hx⟩)
  intro X hx he
  exact hp X (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,he.trans hh⟩)

omit [Fintype α] in
theorem Free.empty_nbr (hf : Free H I) (hx : x ∈ I) : nbr H I x = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hy => hf _ hx _ (mem_nbr.mp hy).1 (mem_nbr.mp hy).2

theorem Optimal.dominate (ho : Optimal H I) (hx : x ∉ I) : 0 < (nbr H I x).card := by
  by_contra! h
  have hn (y : α) (hy : y ∈ I) : ¬ H.Adj x y :=
    fun hxy => (Nat.not_lt.mpr h) (card_pos.mpr ⟨y,mem_nbr.mpr ⟨hy,hxy⟩⟩)
  have ht := ho.size (insert x I) (by
    intro a ha b hb
    rcases mem_insert.mp ha with h | ha <;> rcases mem_insert.mp hb with h' | hb
    · simp [h,h']
    · rw [h]; exact hn _ hb
    · rw [h',H.adj_comm]; exact hn _ ha
    exact ho.free _ ha _ hb)
  rw [card_insert_of_notMem hx] at ht
  omega

theorem Free.outside (hf : Free H I) (hx : x ∈ lonely H I ∨ x ∈ crowded H I) :
    x ∈ Iᶜ := by
  refine mem_compl.mpr fun h => ?_
  simp [lonely,crowded,hf.empty_nbr h] at hx

noncomputable def rich (H : SimpleGraph α) (I : Finset α) :=
  Iᶜ \ lonely H I

noncomputable def due (H : SimpleGraph α) (I : Finset α) (y : α) :=
  (nbr H Iᶜ y).card + (nbr H (rich H I) y).card

theorem new_crowd (hf : Free H I) (x y : α) :
    crowded H (insert y (I.erase x)) \ crowded H I ⊆ nbr H (rich H I) y := by
  intro z hz
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hz
  have h₃ := (mem_filter.mp h₁).2
  have h₄ : (nbr H I z).card < 3 := Nat.lt_of_not_ge fun h =>
    h₂ (mem_filter.mpr ⟨mem_univ z,h⟩)
  have hs : nbr H (insert y (I.erase x)) z ⊆ insert y (nbr H I z) := by
    intro t ht
    simp only [mem_nbr,mem_insert,mem_erase] at ht ⊢
    tauto
  have h₅ := (card_le_card hs).trans (card_insert_le ..)
  have h₆ : H.Adj z y := by
    by_contra hn
    have hh : nbr H (insert y (I.erase x)) z ⊆ nbr H I z := by
      intro t ht
      simp only [mem_nbr,mem_insert,mem_erase] at ht ⊢
      grind
    have := card_le_card hh
    omega
  refine mem_nbr.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_compl.mpr ?_,?_⟩,h₆.symm⟩
  · intro he
    rw [hf.empty_nbr he,card_empty] at h₄ h₅
    omega
  intro he
  have := (mem_filter.mp he).2
  omega

end Erdos600.Structural

open Finset SimpleGraph
open scoped Classical

namespace Erdos600.Structural

variable {α : Type} [Fintype α] {H : SimpleGraph α} {I : Finset α} {x y : α}

def CubicBound (H : SimpleGraph α) := ∀ z, (nbr H univ z).card ≤ 3

theorem lost_crowd (hd : CubicBound H) (hy : y ∉ I) :
    nbr H (crowded H I) x ⊆ crowded H I \ crowded H (insert y (I.erase x)) := by
  intro z hz
  obtain ⟨hz,hxz⟩ := mem_nbr.mp hz
  refine Finset.mem_sdiff.mpr ⟨hz,?_⟩
  intro h
  have ha := eq_of_subset_of_card_le (nbr_mono (subset_univ I) H z)
    ((hd z).trans (mem_filter.mp hz).2)
  have hb := eq_of_subset_of_card_le (nbr_mono (subset_univ (insert y (I.erase x))) H z)
    ((hd z).trans (mem_filter.mp h).2)
  have hh : x ∈ nbr H univ z := mem_nbr.mpr ⟨mem_univ _,hxz.symm⟩
  have hx := (mem_nbr.mp (ha.symm ▸ hh : x ∈ nbr H I z)).1
  have hh' := (mem_nbr.mp (hb.symm ▸ hh : x ∈ nbr H (insert y (I.erase x)) z)).1
  simp [show x ≠ y by rintro rfl; exact hy hx] at hh'

theorem Optimal.exchange (ho : Optimal H I) (hd : CubicBound H) (hx : x ∈ I)
    (hy : y ∈ nbr H (lonely H I) x) :
    (nbr H univ x).card + (if x ∈ active H I then 1 else 0) ≤ 1 + due H I y := by
  obtain ⟨hyl,hxy⟩ := mem_nbr.mp hy
  have hyn := mem_compl.mp (ho.free.outside (Or.inl hyl))
  have he : nbr H I y = {x} := (eq_of_subset_of_card_le
    (singleton_subset_iff.mpr (mem_nbr.mpr ⟨hx,hxy.symm⟩))
    (by rw [(mem_filter.mp hyl).2,card_singleton])).symm
  have hno (a) (ha : a ∈ I.erase x) : ¬ H.Adj y a := by
    intro h
    have hh := mem_nbr.mpr ⟨(mem_erase.mp ha).2,h⟩
    rw [he] at hh
    exact (mem_erase.mp ha).1 (mem_singleton.mp hh)
  let J := insert y (I.erase x)
  have hj : Free H J := by
    intro a ha b hb
    rcases mem_insert.mp ha with h | ha <;> rcases mem_insert.mp hb with h' | hb
    · simp [h,h']
    · rw [h]; exact hno _ hb
    · rw [h',H.adj_comm]; exact hno _ ha
    exact ho.free _ (mem_erase.mp ha).2 _ (mem_erase.mp hb).2
  have hy₀ : y ∉ I.erase x := fun h => hyn (mem_erase.mp h).2
  have hc : J.card = I.card := by
    unfold J
    rw [card_insert_of_notMem hy₀,card_erase_of_mem hx]
    have := card_pos.mpr (show I.Nonempty from ⟨x,hx⟩)
    omega
  have hp := ho.score J hj hc
  unfold penalty at hp
  have ht := add_sum_erase I (fun z => (nbr H univ z).card) hx
  have hsum : ∑ z ∈ J, (nbr H univ z).card =
      (nbr H univ y).card + ∑ z ∈ I.erase x, (nbr H univ z).card := sum_insert hy₀
  rw [hsum] at hp
  have h₀ : (crowded H J \ crowded H I).card ≤ (nbr H (rich H I) y).card :=
    card_le_card (new_crowd ho.free x y)
  have h₁ : (nbr H (crowded H I) x).card ≤ (crowded H I \ crowded H J).card :=
    card_le_card (lost_crowd hd hyn)
  have h₂ : (if x ∈ active H I then 1 else 0) ≤ (nbr H (crowded H I) x).card := by
    split
    · next h => exact card_pos.mpr (mem_filter.mp h).2
    exact Nat.zero_le _
  have h₃ := card_sdiff_add_card_inter (crowded H J) (crowded H I)
  have h₄ := card_sdiff_add_card_inter (crowded H I) (crowded H J)
  rw [inter_comm] at h₄
  have h₅ := nbr_split H I y
  rw [he,card_singleton] at h₅
  unfold due
  omega

theorem term_bound {d a p w : ℕ} (hd : d ≤ 3) (ha : a ≤ 1) (hp : p+a ≤ d)
    (hw : p*(d+a) ≤ p+w) : d+3*p+3*a ≤ 6+w := by
  have hp' : p ≤ 3 := by omega
  interval_cases d <;> interval_cases a <;> interval_cases p <;> omega

theorem Optimal.term (ho : Optimal H I) (hd : CubicBound H) (hx : x ∈ I) :
    (nbr H univ x).card + 3*(nbr H (lonely H I) x).card +
      3*(if x ∈ active H I then 1 else 0) ≤
      6 + ∑ y ∈ nbr H (lonely H I) x, due H I y := by
  apply term_bound (hd x) (by split <;> decide)
  · have hs : nbr H (lonely H I) x ∪ nbr H (crowded H I) x ⊆ nbr H univ x :=
      union_subset (nbr_mono (subset_univ _) _ _) (nbr_mono (subset_univ _) _ _)
    have hdis : Disjoint (nbr H (lonely H I) x) (nbr H (crowded H I) x) := by
      refine Finset.disjoint_left.mpr ?_
      intro y ha hb
      have ha' := (mem_filter.mp (mem_nbr.mp ha).1).2
      have hb' := (mem_filter.mp (mem_nbr.mp hb).1).2
      omega
    have hh := card_le_card hs
    rw [card_union_of_disjoint hdis] at hh
    refine le_trans (Nat.add_le_add_left ?_ _) hh
    split
    · next h => exact card_pos.mpr (mem_filter.mp h).2
    exact Nat.zero_le _
  have hh := sum_le_sum (fun y hy => ho.exchange hd hx hy)
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at hh
  exact hh

end Erdos600.Structural

open Finset SimpleGraph
open scoped Classical

namespace Erdos600.Structural

variable {α : Type} [Fintype α] {H : SimpleGraph α} {I : Finset α}

theorem due_total (hf : Free H I) :
    ∑ x ∈ I, ∑ y ∈ nbr H (lonely H I) x, due H I y ≤
      ∑ y ∈ Iᶜ, (nbr H Iᶜ y).card := by
  have he : ∑ x ∈ I, ∑ y ∈ nbr H (lonely H I) x, due H I y =
      ∑ y ∈ lonely H I, due H I y := by
    simp only [nbr,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y hy => ?_
    have h : I.filter (fun x => H.Adj x y) = nbr H I y := by ext; simp [H.adj_comm _ y]
    rw [← sum_filter,h,sum_const,(mem_filter.mp hy).2,one_smul]
  rw [he]
  have hs : lonely H I ⊆ Iᶜ := fun _ h => hf.outside (.inl h)
  have ha := sum_sdiff (f := fun y => (nbr H Iᶜ y).card) hs
  rw [← ha,add_comm]
  unfold due
  rw [sum_add_distrib,nbr_sum H (lonely H I) (rich H I)]
  exact Nat.add_le_add_left (sum_le_sum fun y _ => card_le_card (nbr_mono hs H y)) _

theorem private_total_nbr (H : SimpleGraph α) (I : Finset α) :
    ∑ x ∈ I, (nbr H (lonely H I) x).card = (lonely H I).card := by
  have hi (y) (hy : y ∈ lonely H I) : (nbr H I y).card = 1 := (mem_filter.mp hy).2
  rw [nbr_sum,sum_congr rfl hi,sum_const,smul_eq_mul,mul_one]

theorem Optimal.local_sum (ho : Optimal H I) (hd : CubicBound H) :
    (∑ x ∈ I, (nbr H univ x).card) + 3*(lonely H I).card + 3*(active H I).card ≤
      6 * I.card + ∑ y ∈ Iᶜ, (nbr H Iᶜ y).card := by
  have hh := sum_le_sum (s := I) fun x hx => ho.term hd hx
  have he : ∑ x ∈ I, (if x ∈ active H I then 1 else 0) = (active H I).card := by
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr (show active H I ⊆ I from filter_subset ..)]
    rfl
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    private_total_nbr,he,sum_add_distrib,sum_const,smul_eq_mul,mul_comm _ 6] at hh
  exact hh.trans (Nat.add_le_add_left (due_total ho.free) _)

theorem Optimal.count_types (ho : Optimal H I) (hd : CubicBound H) :
    (∑ x ∈ I, (nbr H univ x).card) + (lonely H I).card =
      2 * Iᶜ.card + (crowded H I).card := by
  have hi (x) (hx : x ∈ I) : (nbr H univ x).card = (nbr H Iᶜ x).card := by
    simpa [ho.free.empty_nbr hx] using (nbr_split H I x).symm
  have hh (y) (hy : y ∈ Iᶜ) : (nbr H I y).card + (if y ∈ lonely H I then 1 else 0) =
      2 + (if y ∈ crowded H I then 1 else 0) := by
    have h₁ := ho.dominate (mem_compl.mp hy)
    have h₂ := (card_le_card (nbr_mono (subset_univ I) H y)).trans (hd y)
    simp only [lonely,crowded,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  have hl : lonely H I ⊆ Iᶜ := fun _ h => ho.free.outside (.inl h)
  have hc : crowded H I ⊆ Iᶜ := fun _ h => ho.free.outside (.inr h)
  have hs := sum_congr rfl hh
  rw [sum_add_distrib,sum_add_distrib,sum_boole,sum_boole,filter_mem_eq_inter,
    filter_mem_eq_inter,inter_eq_right.mpr hl,inter_eq_right.mpr hc,sum_const,
    smul_eq_mul,mul_comm _ 2] at hs
  rw [sum_congr rfl hi,nbr_sum]
  exact hs

theorem Optimal.global_bound (ho : Optimal H I) (hd : CubicBound H) :
    6 * Fintype.card α + 3*((active H I).card + (crowded H I).card) ≤
      12 * I.card + ∑ x, (nbr H univ x).card := by
  have hp := ho.count_types hd
  have hq := ho.local_sum hd
  have hh := sum_congr (s₁ := Iᶜ) rfl (fun y _ => nbr_split H I y)
  rw [sum_add_distrib,nbr_sum H Iᶜ I] at hh
  have he : ∑ x ∈ I, (nbr H Iᶜ x).card = ∑ x ∈ I, (nbr H univ x).card := by
    refine sum_congr rfl fun x hx => ?_
    simpa [ho.free.empty_nbr hx] using nbr_split H I x
  rw [he] at hh
  have ht := sum_add_sum_compl I (fun x => (nbr H univ x).card)
  have hn := card_add_card_compl I
  omega

end Erdos600.Structural

open Finset SimpleGraph
open scoped Classical

namespace Erdos600.Structural

theorem thin_independent {α : Type} [Fintype α] {H : SimpleGraph α} (hd : CubicBound H) :
    ∃ J : Finset α, Free H J ∧ (∀ y, (nbr H J y).card ≤ 2) ∧
      6 * Fintype.card α ≤ 12 * J.card + ∑ x, (nbr H univ x).card := by
  obtain ⟨I,ho⟩ := optimal_exists H
  let f := nbr H (crowded H I)
  have he (y) (hy : y ∈ crowded H I) : links (active H I) f y = nbr H I y := by
    ext x
    simp only [mem_links,active,mem_filter,f,mem_nbr]
    constructor
    · exact fun h => ⟨h.1.1,h.2.2.symm⟩
    exact fun h => ⟨⟨h.1,y,mem_nbr.mpr ⟨hy,h.2.symm⟩⟩,hy,h.2.symm⟩
  have hc (y) (hy : y ∈ crowded H I) : (links (active H I) f y).card = 3 := by
    rw [he y hy]
    exact le_antisymm ((card_le_card (nbr_mono (subset_univ I) H y)).trans (hd y))
      (mem_filter.mp hy).2
  obtain ⟨C,hC,hb,hs⟩ := triple_cover (active H I) (crowded H I) f
    (fun _ _ => filter_subset ..) hc
  have hi : C ⊆ I := hC.trans (filter_subset ..)
  refine ⟨I \ C,fun _ ha _ hb => ho.free _ (Finset.mem_sdiff.mp ha).1 _
    (Finset.mem_sdiff.mp hb).1,?_,?_⟩
  · intro y
    by_contra! h
    have hh := nbr_mono (show I \ C ⊆ I from sdiff_subset) H y
    have hy : y ∈ crowded H I := mem_filter.mpr ⟨mem_univ _,h.trans_le (card_le_card hh)⟩
    obtain ⟨x,hx,hxy⟩ := mem_biUnion.mp (hb hy)
    have he := eq_of_subset_of_card_le hh
      (((card_le_card (nbr_mono (subset_univ I) H y)).trans (hd y)).trans h)
    have hmem : x ∈ nbr H (I \ C) y := by
      rw [he]
      exact mem_nbr.mpr ⟨hi hx,(mem_nbr.mp hxy).2.symm⟩
    exact (Finset.mem_sdiff.mp (mem_nbr.mp hmem).1).2 hx
  have := ho.global_bound hd
  have := card_sdiff_add_card_eq_card hi
  omega

end Erdos600.Structural

/-! ## Selecting triples with no additional triple in their union -/

open Finset SimpleGraph
open scoped Classical

namespace Erdos600.Structural

variable {α β : Type} [Fintype α] [DecidableEq β] {F : α → Finset β} {E : Finset β}

def meeting (F : α → Finset β) : SimpleGraph α where
  Adj x y := x ≠ y ∧ ¬ Disjoint (F x) (F y)
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm,fun he => h.2 he.symm⟩
  loopless := by constructor; intro x h; exact h.1 rfl

structure TripleSystem (F : α → Finset β) (E : Finset β) : Prop where
  size : ∀ x, (F x).card = 3
  sub : ∀ x, F x ⊆ E
  span : ∀ e ∈ E, (links univ F e).card ∈ Icc 1 2
  linear : ∀ x y, x ≠ y → (F x ∩ F y).card ≤ 1

theorem TripleSystem.row (_ht : TripleSystem F E) (x : α) :
    (nbr (meeting F) univ x).card ≤ ∑ e ∈ F x, ((links univ F e).card - 1) := by
  let g (e : β) := (links univ F e).erase x
  have hs : nbr (meeting F) univ x ⊆ (F x).biUnion g := by
    intro y hy
    obtain ⟨hne,h⟩ := (mem_nbr.mp hy).2
    obtain ⟨e,he,hf⟩ := Finset.not_disjoint_iff.mp h
    exact mem_biUnion.mpr ⟨e,he,mem_erase.mpr ⟨hne.symm,mem_links.mpr ⟨mem_univ _,hf⟩⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  refine (sum_congr rfl ?_).le
  intro e he
  exact card_erase_of_mem (mem_links.mpr ⟨mem_univ _,he⟩)

theorem TripleSystem.cubic (ht : TripleSystem F E) : CubicBound (meeting F) := by
  intro x
  have hh (e) (he : e ∈ F x) : (links univ F e).card - 1 ≤ 1 := by
    have := (mem_Icc.mp (ht.span e (ht.sub x he))).2
    omega
  exact (ht.row x).trans ((sum_le_sum hh).trans (by simp [ht.size]))

theorem TripleSystem.total (ht : TripleSystem F E) :
    2 * E.card + ∑ x, (nbr (meeting F) univ x).card ≤ 6 * Fintype.card α := by
  let g := fun e => (links univ F e).card - 1
  have he (x : α) : ∑ e ∈ F x, g e = ∑ e ∈ E, if e ∈ F x then g e else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (ht.sub x)]
  have hs : ∑ x, ∑ e ∈ F x, g e = ∑ e ∈ E, 2 * g e := by
    simp_rw [he]
    rw [sum_comm]
    apply sum_congr rfl
    intro e he
    rw [← sum_filter,sum_const,smul_eq_mul]
    have heq : univ.filter (fun x => e ∈ F x) = links univ F e := by ext; simp
    rw [heq]
    have hh := mem_Icc.mp (ht.span e he)
    unfold g
    rcases (show (links univ F e).card = 1 ∨ (links univ F e).card = 2 by omega) with h | h <;> simp [h]
  have hc := sides_sum (A := univ) (f := F) (B := E) (fun x _ => ht.sub x)
  simp_rw [ht.size] at hc
  rw [sum_const,card_univ,smul_eq_mul] at hc
  have hg (e) (he : e ∈ E) : g e + 1 = (links univ F e).card :=
    Nat.sub_add_cancel (mem_Icc.mp (ht.span e he)).1
  have hi := sum_congr rfl hg
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at hi
  rw [← mul_sum] at hs
  have hd : ∑ x, (nbr (meeting F) univ x).card ≤ ∑ x, ∑ e ∈ F x, g e :=
    sum_le_sum (fun x _ => ht.row x)
  omega

theorem clean_triples (ht : TripleSystem F E) :
    ∃ J : Finset α, (↑J : Set α).PairwiseDisjoint F ∧
      (∀ x, F x ⊆ J.biUnion F → x ∈ J) ∧ E.card ≤ 2*(J.biUnion F).card := by
  obtain ⟨J,hj,hn,hs⟩ := thin_independent ht.cubic
  have hd : (↑J : Set α).PairwiseDisjoint F := by
    intro x hx y hy he
    exact not_not.mp fun h => hj x hx y hy ⟨he,h⟩
  refine ⟨J,hd,?_,?_⟩
  · intro x hx
    by_contra h
    have hsub : F x ⊆ (nbr (meeting F) J x).biUnion (fun y => F x ∩ F y) := by
      intro e he
      obtain ⟨y,hy,hye⟩ := mem_biUnion.mp (hx he)
      exact mem_biUnion.mpr ⟨y,mem_nbr.mpr ⟨hy,fun hh => h (hh.symm ▸ hy),
        Finset.not_disjoint_iff.mpr ⟨e,he,hye⟩⟩,mem_inter.mpr ⟨he,hye⟩⟩
    have hle := (card_le_card hsub).trans (union_bound (m := 1) fun y hy =>
      ht.linear x y (mem_nbr.mp hy).2.1)
    rw [ht.size,mul_one] at hle
    have := hn x
    omega
  rw [card_biUnion hd,sum_congr rfl (fun x _ => ht.size x),sum_const,smul_eq_mul]
  have := ht.total
  omega

end Erdos600.Structural

/-! ## Half extraction for graphs with one or two triangles per edge -/

open Finset SimpleGraph
open scoped Classical

namespace Erdos600.Structural

variable {n : ℕ} {G H : SimpleGraph (Fin n)}

abbrev TriangleIndex (G : SimpleGraph (Fin n)) := ↥(G.cliqueFinset 3)

noncomputable def triEdges (G : SimpleGraph (Fin n)) (t : TriangleIndex G) :=
  G.edgeFinset.filter fun e => e.toFinset ⊆ t.val

theorem tri_mem {t : TriangleIndex G} {a b : Fin n} :
    s(a,b) ∈ triEdges G t ↔ G.Adj a b ∧ a ∈ t.val ∧ b ∈ t.val := by
  simp only [triEdges,mem_filter,mem_edgeFinset,Sym2.toFinset_mk_eq,
    insert_subset_iff,singleton_subset_iff]
  rfl

theorem tri_size (t : TriangleIndex G) : (triEdges G t).card = 3 := by
  obtain ⟨a,b,c,hab,hac,hbc,ht⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp t.property)
  have he : triEdges G t = {s(a,b),s(a,c),s(b,c)} := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only [tri_mem,ht,mem_insert,mem_singleton,Sym2.eq_iff]
      have hxy : G.Adj x y → x ≠ y := fun h => h.ne
      have := hab.symm
      have := hac.symm
      have := hbc.symm
      grind
  rw [he]
  simp [hab.ne,hac.ne,hbc.ne,hab.ne.symm,hbc.ne.symm]

theorem triangles_def (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    G.trianglesContaining e = (G.cliqueFinset 3).filter fun t => e.toFinset ⊆ t := by
  unfold SimpleGraph.trianglesContaining
  congr! 4

theorem tri_span (e : Sym2 (Fin n)) (he : e ∈ G.edgeFinset) :
    (links univ (triEdges G) e).card = (G.trianglesContaining e).card := by
  rw [triangles_def]
  apply card_bij (fun t _ => t.val)
  · intro t ht
    exact mem_filter.mpr ⟨t.property,(mem_filter.mp (mem_links.mp ht).2).2⟩
  · intro t _ u _ h
    exact Subtype.ext h
  intro t ht
  obtain ⟨ht,hh⟩ := mem_filter.mp ht
  exact ⟨⟨t,ht⟩,mem_links.mpr ⟨mem_univ _,mem_filter.mpr ⟨he,hh⟩⟩,rfl⟩

theorem tri_linear (t u : TriangleIndex G) (hne : t ≠ u) :
    (triEdges G t ∩ triEdges G u).card ≤ 1 := by
  have ht := ((G.isNClique_iff).mp (mem_cliqueFinset_iff.mp t.property)).2
  have hu := ((G.isNClique_iff).mp (mem_cliqueFinset_iff.mp u.property)).2
  have hlt : (t.val ∩ u.val).card ≤ 2 := by
    by_contra! h
    have h₁ := eq_of_subset_of_card_le inter_subset_left (show t.val.card ≤ (t.val ∩ u.val).card by omega)
    have h₂ := eq_of_subset_of_card_le inter_subset_right (show u.val.card ≤ (t.val ∩ u.val).card by omega)
    exact hne (Subtype.ext (h₁.symm.trans h₂))
  apply card_le_one.mpr
  intro e he f hf
  induction e using Sym2.ind with
  | h a b =>
    induction f using Sym2.ind with
    | h c d =>
      simp only [mem_inter,tri_mem] at he hf
      have hab := he.1.1.ne
      have hcd := hf.1.1.ne
      have hsub : ({a,b} : Finset (Fin n)) ⊆ t.val ∩ u.val :=
        insert_subset (mem_inter.mpr ⟨he.1.2.1,he.2.2.1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨he.1.2.2,he.2.2.2⟩))
      have hh := eq_of_subset_of_card_le hsub (by rw [card_pair hab]; exact hlt)
      have hc : c ∈ t.val ∩ u.val := mem_inter.mpr ⟨hf.1.2.1,hf.2.2.1⟩
      have hd : d ∈ t.val ∩ u.val := mem_inter.mpr ⟨hf.1.2.2,hf.2.2.2⟩
      simp only [← hh,mem_insert,mem_singleton,Sym2.eq_iff] at hc hd ⊢
      grind

theorem triangle_system (hg : Admissible G 3) : TripleSystem (triEdges G) G.edgeFinset := by
  refine ⟨tri_size,fun _ => filter_subset ..,?_,tri_linear⟩
  intro e he
  rw [tri_span e he,mem_Icc]
  obtain ⟨h₁,h₂⟩ := admissible_iff.mp hg e he
  exact ⟨card_pos.mpr h₁,Nat.lt_succ_iff.mp h₂⟩

theorem clique_transfer (_hle : H ≤ G) (t : TriangleIndex G) :
    t.val ∈ H.cliqueFinset 3 ↔ triEdges G t ⊆ H.edgeFinset := by
  obtain ⟨hc,hn⟩ := (G.isNClique_iff).mp (mem_cliqueFinset_iff.mp t.property)
  constructor
  · intro ht e
    have hh := ((H.isNClique_iff).mp (mem_cliqueFinset_iff.mp ht)).1
    induction e using Sym2.ind with
    | h a b =>
      intro he
      obtain ⟨hab,ha,hb⟩ := tri_mem.mp he
      exact mem_edgeFinset.mpr (hh ha hb hab.ne)
  intro hs
  refine mem_cliqueFinset_iff.mpr ((H.isNClique_iff).mpr ⟨?_,hn⟩)
  intro a ha b hb hne
  exact mem_edgeFinset.mp (hs (tri_mem.mpr ⟨hc ha hb hne,ha,hb⟩))

end Erdos600.Structural

open Finset SimpleGraph
open scoped Classical

namespace Erdos600.Structural

variable {n : ℕ} {G H : SimpleGraph (Fin n)}

theorem exact_triples (hle : H ≤ G) (J : Finset (TriangleIndex G))
    (he : H.edgeFinset = J.biUnion (triEdges G))
    (hd : (↑J : Set (TriangleIndex G)).PairwiseDisjoint (triEdges G))
    (hc : ∀ t, triEdges G t ⊆ J.biUnion (triEdges G) → t ∈ J) :
    Admissible H 2 := by
  apply admissible_iff.mpr
  intro e he'
  have hg := edgeFinset_mono hle he'
  rw [he] at he'
  obtain ⟨t,ht,het⟩ := mem_biUnion.mp he'
  have ht' : t.val ∈ H.cliqueFinset 3 := by
    apply (clique_transfer hle t).mpr
    rw [he]
    exact fun _ hh => mem_biUnion.mpr ⟨_,ht,hh⟩
  have he₀ : t.val ∈ H.trianglesContaining e := by
    rw [triangles_def]
    exact mem_filter.mpr ⟨ht',(mem_filter.mp het).2⟩
  have hh (u) (hu : u ∈ H.trianglesContaining e) : u = t.val := by
    rw [triangles_def] at hu
    obtain ⟨hu₀,he₁⟩ := mem_filter.mp hu
    have hu' : u ∈ G.cliqueFinset 3 := by
      obtain ⟨hu,hc⟩ := (H.isNClique_iff).mp (mem_cliqueFinset_iff.mp hu₀)
      exact mem_cliqueFinset_iff.mpr ((G.isNClique_iff).mpr
        ⟨fun _ ha _ hb hne => hle (hu ha hb hne),hc⟩)
    let w : TriangleIndex G := ⟨u,hu'⟩
    have hw : w ∈ J := hc w (he ▸ (clique_transfer hle w).mp hu₀)
    have hwt : w = t := by
      by_contra hn
      exact Finset.disjoint_left.mp (hd hw ht hn) (mem_filter.mpr ⟨hg,he₁⟩) het
    exact congrArg Subtype.val hwt
  exact ⟨⟨_,he₀⟩,Nat.lt_succ_iff.mpr (card_le_one.mpr fun _ h _ h' =>
    (hh _ h).trans (hh _ h').symm)⟩

theorem half_extract (hg : Admissible G 3) :
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ Admissible H 2 ∧
      G.edgeFinset.card ≤ 2*H.edgeFinset.card := by
  obtain ⟨J,hd,hc,hs⟩ := clean_triples (triangle_system hg)
  let A := J.biUnion (triEdges G)
  have hA : A ⊆ G.edgeFinset := biUnion_subset.mpr fun _ _ => filter_subset ..
  let H := G.deleteEdges ↑(G.edgeFinset \ A)
  have hed : H.edgeFinset = A := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_edgeFinset]
      change H.Adj a b ↔ _
      rw [show H = G.deleteEdges ↑(G.edgeFinset \ A) from rfl,deleteEdges_adj]
      simp only [mem_coe,Finset.mem_sdiff,mem_edgeFinset]
      have h : s(a,b) ∈ A → G.Adj a b := fun he => mem_edgeFinset.mp (hA he)
      change G.Adj a b ∧ ¬ (G.Adj a b ∧ s(a,b) ∉ A) ↔ _
      tauto
  have hle : H ≤ G := deleteEdges_le _
  have he : @edgeFinset (Fin n) H (@fintypeEdgeSet (Fin n) H _ (fun a b => Classical.propDecidable (H.Adj a b))) = A := by
    convert! hed using 2
  exact ⟨H,hle,exact_triples hle J he hd hc,by rw [he]; exact hs⟩

theorem half_threshold (n : ℕ) : eFunction n 3 < 2*eFunction n 2 := by
  obtain ⟨G,hg,he⟩ := extremizer n 3
  obtain ⟨H,_,hh,hs⟩ := half_extract hg
  have := hh.lt_threshold
  omega

theorem ratio_two_bound (n : ℕ) : (eFunction n 3 : ℝ) / eFunction n 2 < 2 := by
  have hp : (0 : ℝ) < eFunction n 2 := by exact_mod_cast threshold_pos n 2
  rw [div_lt_iff₀ hp]
  exact_mod_cast half_threshold n

end Erdos600.Structural

/-! ## Lowering the maximum book size at cost two per full spine -/

open Finset SimpleGraph
open scoped Classical

namespace Erdos600.Structural

variable {n r : ℕ} {G H : SimpleGraph (Fin n)} {x y a b z : Fin n}

noncomputable def fullSpines (G : SimpleGraph (Fin n)) (r : ℕ) :=
  G.edgeFinset.filter fun e => (book G e).card = r

@[simp] theorem mem_fullSpines :
    s(x,y) ∈ fullSpines G r ↔ G.Adj x y ∧ (pages G x y).card = r := by
  simp [fullSpines]

theorem full_decrease (hg : Admissible G (r+1)) (hl : H ≤ G)
    (hxy : G.Adj x y) (hc : (pages G x y).card = r)
    (ht : H.Adj x y → pages H x y ≠ pages G x y) :
    (fullSpines H r).card < (fullSpines G r).card := by
  apply card_lt_card
  constructor
  · intro e
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_fullSpines,mem_fullSpines]
      rintro ⟨he,hc⟩
      have hh := card_le_card (pages_mono (a := a) (b := b) hl)
      have := (hg (hl he)).2
      exact ⟨hl he,by omega⟩
  intro hs
  obtain ⟨h,hc'⟩ := mem_fullSpines.mp (hs (mem_fullSpines.mpr ⟨hxy,hc⟩))
  exact ht h (eq_of_subset_of_card_le (pages_mono hl) (by omega))

noncomputable def peel (G : SimpleGraph (Fin n)) (x y : Fin n) :=
  repaired G {s(x,y)}

theorem peel_omits (G : SimpleGraph (Fin n)) (x y : Fin n) : ¬ (peel G x y).Adj x y :=
  fun h => (deleteEdges_adj.mp h.1).2 (mem_singleton_self _)

theorem peel_lost (hg : Admissible G (r+1)) (hab : G.Adj a b)
    (he : s(a,b) ≠ s(x,y)) (hn : ¬ (peel G x y).Adj a b) :
    (pages G a b).card = 1 ∧
      ∃ t ∈ pages G x y, s(a,b) = s(x,t) ∨ s(a,b) = s(y,t) := by
  have lost (w) (hw : w ∈ pages G a b) : s(a,w) = s(x,y) ∨ s(b,w) = s(x,y) := by
    obtain ⟨ha,hb⟩ := mem_pages.mp hw
    by_contra! h
    exact hn ⟨deleteEdges_adj.mpr ⟨hab,fun ht => he (mem_singleton.mp ht)⟩,
      w,mem_pages.mpr ⟨deleteEdges_adj.mpr ⟨ha,fun ht => h.1 (mem_singleton.mp ht)⟩,
        deleteEdges_adj.mpr ⟨hb,fun ht => h.2 (mem_singleton.mp ht)⟩⟩⟩
  have hl : (pages G a b).card ≤ 1 := by
    apply card_le_one.mpr
    intro w hw t ht
    have h₁ := lost w hw
    have h₂ := lost t ht
    simp only [Sym2.eq_iff] at h₁ h₂ he
    have := hab.ne
    grind
  have hp := card_pos.mpr (hg hab).1
  refine ⟨by omega,?_⟩
  obtain ⟨w,hw⟩ := (hg hab).1
  have hh := lost w hw
  obtain ⟨ha,hb⟩ := mem_pages.mp hw
  simp only [Sym2.eq_iff] at hh
  rcases hh with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨b,mem_pages.mpr ⟨hab,hb.symm⟩,Or.inl rfl⟩
  · exact ⟨b,mem_pages.mpr ⟨hb.symm,hab⟩,Or.inr rfl⟩
  · exact ⟨a,mem_pages.mpr ⟨hab.symm,ha.symm⟩,Or.inl Sym2.eq_swap⟩
  · exact ⟨a,mem_pages.mpr ⟨ha.symm,hab.symm⟩,Or.inr Sym2.eq_swap⟩

end Erdos600.Structural

open Finset SimpleGraph
open scoped Classical

namespace Erdos600.Structural

variable {n r : ℕ} {G H : SimpleGraph (Fin n)} {x y a b z : Fin n}

theorem side_cost (hg : Admissible G (r+1)) (hxy : G.Adj x y)
    (hc : 2 ≤ (pages G x y).card) (hz : z ∈ pages G x y)
    (hs : (pages G x z).card = 1) :
    G.edgeFinset.card ≤ (peel G x z).edgeFinset.card + 2 := by
  obtain ⟨_,hyz⟩ := mem_pages.mp hz
  have hh : pages G x z = {y} := (eq_of_subset_of_card_le
    (singleton_subset_iff.mpr (mem_pages.mpr ⟨hxy,hyz.symm⟩)) (by rw [hs,card_singleton])).symm
  have hd : G.edgeFinset ⊆ insert s(x,z) (insert s(z,y) (peel G x z).edgeFinset) := by
    intro e
    induction e using Sym2.ind with
    | h a b =>
      intro he
      by_cases h : s(a,b) = s(x,z)
      · exact mem_insert.mpr (.inl h)
      by_cases hn : (peel G x z).Adj a b
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_edgeFinset.mpr hn))
      obtain ⟨hp,t,ht,h₁|h₂⟩ := peel_lost hg (mem_edgeFinset.mp he) h hn
      · have ht' : t = y := mem_singleton.mp (hh ▸ ht)
        subst t
        have he' : (book G s(a,b)).card = 1 := hp
        rw [h₁,book_pair] at he'
        omega
      have ht' : t = y := mem_singleton.mp (hh ▸ ht)
      subst t
      exact mem_insert_of_mem (mem_insert.mpr (.inl h₂))
  exact (card_le_card hd).trans
    ((card_insert_le ..).trans (Nat.add_le_add_right (card_insert_le ..) _))

theorem bare_cost (hg : Admissible G (r+1)) (x y : Fin n)
    (hs : ∀ t ∈ pages G x y, (pages G x t).card ≠ 1 ∧ (pages G y t).card ≠ 1) :
    G.edgeFinset.card ≤ (peel G x y).edgeFinset.card + 1 := by
  have hd : G.edgeFinset ⊆ insert s(x,y) (peel G x y).edgeFinset := by
    intro e
    induction e using Sym2.ind with
    | h a b =>
      intro he
      by_cases h : s(a,b) = s(x,y)
      · exact mem_insert.mpr (.inl h)
      by_cases hn : (peel G x y).Adj a b
      · exact mem_insert_of_mem (mem_edgeFinset.mpr hn)
      obtain ⟨hp,t,ht,hh⟩ := peel_lost hg (mem_edgeFinset.mp he) h hn
      have h₁ : (book G s(a,b)).card = 1 := hp
      rcases hh with h | h <;> rw [h,book_pair] at h₁
      · exact ((hs t ht).1 h₁).elim
      exact ((hs t ht).2 h₁).elim
  exact (card_le_card hd).trans (card_insert_le ..)

theorem side_step (hg : Admissible G (r+1)) (hr : 2 ≤ r) (hxy : G.Adj x y)
    (hc : (pages G x y).card = r) (hz : z ∈ pages G x y)
    (hs : (pages G x z).card = 1) :
    ∃ H, H ≤ G ∧ Admissible H (r+1) ∧ G.edgeFinset.card ≤ H.edgeFinset.card + 2 ∧
      (fullSpines H r).card < (fullSpines G r).card := by
  refine ⟨peel G x z,repaired_le ..,supported_admissible hg (deleteEdges_le _),
    side_cost hg hxy (hc.symm ▸ hr) hz hs,full_decrease hg (repaired_le ..) hxy hc ?_⟩
  intro _ he
  have hh : z ∈ pages (peel G x z) x y := by rw [he]; exact hz
  exact peel_omits G x z (mem_pages.mp hh).1

theorem peel_step (hg : Admissible G (r+1)) (hr : 2 ≤ r)
    (hn : (fullSpines G r).Nonempty) :
    ∃ H, H ≤ G ∧ Admissible H (r+1) ∧ G.edgeFinset.card ≤ H.edgeFinset.card + 2 ∧
      (fullSpines H r).card < (fullSpines G r).card := by
  obtain ⟨e,he⟩ := hn
  induction e using Sym2.ind with
  | h x y =>
    obtain ⟨hxy,hc⟩ := mem_fullSpines.mp he
    by_cases h₁ : ∃ t ∈ pages G x y, (pages G x t).card = 1
    · obtain ⟨t,ht,hs⟩ := h₁
      exact side_step hg hr hxy hc ht hs
    by_cases h₂ : ∃ t ∈ pages G x y, (pages G y t).card = 1
    · obtain ⟨t,ht,hs⟩ := h₂
      rw [pages_swap] at ht hc
      exact side_step hg hr hxy.symm hc ht hs
    have hh := bare_cost hg x y fun t ht =>
      ⟨fun h => h₁ ⟨t,ht,h⟩,fun h => h₂ ⟨t,ht,h⟩⟩
    refine ⟨peel G x y,repaired_le ..,supported_admissible hg (deleteEdges_le _),
      by omega,full_decrease hg (repaired_le ..) hxy hc ?_⟩
    exact fun h => (peel_omits G x y h).elim

theorem peel_full {G : SimpleGraph (Fin n)} (hg : Admissible G (r+1)) (hr : 2 ≤ r) :
    ∃ H, H ≤ G ∧ Admissible H r ∧
      G.edgeFinset.card ≤ H.edgeFinset.card + 2 * (fullSpines G r).card := by
  by_cases hn : (fullSpines G r).Nonempty
  · obtain ⟨H,hl,hh,hc,hf⟩ := peel_step hg hr hn
    obtain ⟨K,hk,ha,hb⟩ := peel_full hh hr
    exact ⟨K,hk.trans hl,ha,by omega⟩
  refine ⟨G,le_rfl,?_,by omega⟩
  intro a b hab
  have h := (hg hab).2
  have hh : (pages G a b).card ≠ r := fun he =>
    hn ⟨_,mem_fullSpines.mpr ⟨hab,he⟩⟩
  exact ⟨(hg hab).1,by omega⟩
termination_by (fullSpines G r).card

theorem full_bound (hr : 2 ≤ r) (hg : Admissible G (r+1)) :
    G.edgeFinset.card < eFunction n r + 2*(fullSpines G r).card := by
  obtain ⟨H,_,hh,hc⟩ := peel_full hg hr
  have := hh.lt_threshold
  omega

end Erdos600.Structural

/-! ## Independent edge sampling with a two-edge repair cost -/

open Finset
open scoped Classical

namespace Erdos600.Structural

variable {α β : Type} {X : Finset α} {p : ℝ} {a b : α}

noncomputable def sampleMean (X : Finset α) (p : ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ S ∈ X.powerset, p^S.card * (1-p)^(X.card-S.card) * f S

theorem sample_mono (hp : 0 ≤ p) (hp' : p ≤ 1) {f g : Finset α → ℝ}
    (h : ∀ S ⊆ X, f S ≤ g S) : sampleMean X p f ≤ sampleMean X p g := by
  apply sum_le_sum
  intro S hs
  exact mul_le_mul_of_nonneg_left (h _ (mem_powerset.mp hs))
    (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _))

theorem sample_sub (X : Finset α) (p : ℝ) (f g : Finset α → ℝ) :
    sampleMean X p (fun S => f S - g S) = sampleMean X p f - sampleMean X p g := by
  simp [sampleMean,mul_sub,sum_sub_distrib]

theorem sample_mul (X : Finset α) (p c : ℝ) (f : Finset α → ℝ) :
    sampleMean X p (fun S => c*f S) = c*sampleMean X p f := by
  unfold sampleMean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem sample_sum (X : Finset α) (p : ℝ) (Y : Finset β) (f : β → Finset α → ℝ) :
    sampleMean X p (fun S => ∑ y ∈ Y, f y S) = ∑ y ∈ Y, sampleMean X p (f y) := by
  simp only [sampleMean,mul_sum]
  rw [sum_comm]

variable [DecidableEq α]

theorem sample_insert (ha : a ∉ X) (p : ℝ) (f : Finset α → ℝ) :
    sampleMean (insert a X) p f =
      (1-p)*sampleMean X p f + p*sampleMean X p (fun S => f (insert a S)) := by
  unfold sampleMean
  rw [sum_powerset_insert ha,mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro S hs
    have hh := card_le_card (mem_powerset.mp hs)
    rw [card_insert_of_notMem ha,Nat.succ_sub hh,pow_succ]
    ring
  apply sum_congr rfl
  intro S hs
  have hn : a ∉ S := fun h => ha (mem_powerset.mp hs h)
  rw [card_insert_of_notMem ha,card_insert_of_notMem hn,Nat.add_sub_add_right,pow_succ]
  ring

theorem sample_const (X : Finset α) (p c : ℝ) : sampleMean X p (fun _ => c) = c := by
  induction X using Finset.induction_on with
  | empty => simp [sampleMean]
  | insert x X hx ih => rw [sample_insert hx,ih]; ring

theorem sample_one (ha : a ∈ X) (p : ℝ) (f : Finset α → ℝ)
    (hf : ∀ S, f (insert a S) = f S) :
    sampleMean X p (fun S => if a ∈ S then f S else 0) = p * sampleMean X p f := by
  rw [← insert_erase ha,sample_insert (notMem_erase _ _),sample_insert (notMem_erase _ _) p f]
  simp only [mem_insert_self,↓reduceIte,hf]
  have hz : sampleMean (X.erase a) p (fun S => if a ∈ S then f S else 0) = 0 := by
    apply sum_eq_zero
    intro S hs
    have hn : a ∉ S := fun h => (mem_erase.mp (mem_powerset.mp hs h)).1 rfl
    simp [hn]
  rw [hz]
  ring

theorem sample_both (ha : a ∈ X) (hb : b ∈ X) (hne : a ≠ b) (p : ℝ) (f : Finset α → ℝ)
    (hf : ∀ S, f (insert a S) = f S) (hg : ∀ S, f (insert b S) = f S) :
    sampleMean X p (fun S => if a ∈ S ∧ b ∈ S then f S else 0) =
      p^2 * sampleMean X p f := by
  have h := sample_one ha p (fun S => if b ∈ S then f S else 0) (by
    intro S; simp [hne.symm,hf])
  simp only [← ite_and] at h
  rw [h,sample_one hb p f hg,pow_two,mul_assoc]

end Erdos600.Structural

open Finset
open scoped Classical

namespace Erdos600.Structural

variable {α β : Type} [DecidableEq α] [DecidableEq β] {X : Finset α} {P : Finset β}
  {a b : α} {p : ℝ} {f g : β → α}

noncomputable def demand (f g : β → α) (P : Finset β) (all : Bool) (S : Finset α) : ℝ :=
  if ∀ z ∈ P, (f z ∈ S ∧ g z ∈ S) ↔ all = true then 1 else 0

omit [DecidableEq β] in
theorem ignore_one (P : Finset β) (f g : β → α) (all : Bool)
    (h : ∀ t ∈ P, f t ≠ a ∧ g t ≠ a) (S : Finset α) :
    demand f g P all (insert a S) = demand f g P all S := by
  apply if_congr _ rfl rfl
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  simp [(h z hz).1,(h z hz).2]

theorem demand_mean (X : Finset α) (P : Finset β) (p : ℝ) (all : Bool)
    (hs : ∀ z ∈ P, f z ∈ X ∧ g z ∈ X)
    (hn : ∀ z ∈ P, f z ≠ g z)
    (hd : ∀ z ∈ P, ∀ t ∈ P, t ≠ z →
      (f t ≠ f z ∧ g t ≠ f z) ∧ (f t ≠ g z ∧ g t ≠ g z)) :
    sampleMean X p (demand f g P all) = (if all then p^2 else 1-p^2)^P.card := by
  induction P using Finset.induction_on with
  | empty =>
    have he : demand f g ∅ all = fun _ => 1 := by ext; simp [demand]
    rw [he,sample_const,card_empty,pow_zero]
  | insert z P hz ih =>
    have h₀ : z ∈ insert z P := mem_insert_self ..
    have hh (t) (ht : t ∈ P) := hd z h₀ t (mem_insert_of_mem ht)
      (by rintro rfl; exact hz ht)
    have h₁ := sample_both (hs z h₀).1 (hs z h₀).2 (hn z h₀) p (demand f g P all)
      (ignore_one P f g all (fun t ht => (hh t ht).1))
      (ignore_one P f g all (fun t ht => (hh t ht).2))
    have h₂ := ih (fun t ht => hs t (mem_insert_of_mem ht))
      (fun t ht => hn t (mem_insert_of_mem ht))
      (fun t ht u hu => hd t (mem_insert_of_mem ht) u (mem_insert_of_mem hu))
    rw [card_insert_of_notMem hz,pow_succ]
    cases all
    · have he : demand f g (insert z P) false = fun S =>
          demand f g P false S - (if f z ∈ S ∧ g z ∈ S then demand f g P false S else 0) := by
        funext S
        by_cases h : f z ∈ S ∧ g z ∈ S
        · simp [demand,h.1,h.2]
        simp only [demand,forall_mem_insert,iff_false,Bool.false_eq_true,h,not_false_eq_true,
          true_and,↓reduceIte,sub_zero]
      rw [he,sample_sub,h₁,h₂]
      simp only [Bool.false_eq_true,↓reduceIte]
      ring
    have he : demand f g (insert z P) true = fun S =>
        if f z ∈ S ∧ g z ∈ S then demand f g P true S else 0 := by
      funext S
      simp only [demand,forall_mem_insert,iff_true,ite_and]
    rw [he,h₁,h₂]
    simp [mul_comm]

end Erdos600.Structural

open Finset SimpleGraph
open scoped Classical

namespace Erdos600.Structural

variable {n r : ℕ} {G H : SimpleGraph (Fin n)} {x y : Fin n}

abbrev EdgeSet600 (n : ℕ) := Finset (Sym2 (Fin n))

noncomputable def kept (G : SimpleGraph (Fin n)) (S : EdgeSet600 n) :=
  G.deleteEdges (↑S : Set (Sym2 (Fin n)))ᶜ

noncomputable def cleaned (G : SimpleGraph (Fin n)) (S : EdgeSet600 n) :=
  supported (kept G S)

theorem kept_edge (S : EdgeSet600 n) :
    (kept G S).Adj x y ↔ G.Adj x y ∧ s(x,y) ∈ S := by
  simp [kept,deleteEdges_adj]

theorem kept_le (G : SimpleGraph (Fin n)) (S : EdgeSet600 n) : kept G S ≤ G :=
  deleteEdges_le _

theorem cleaned_le (G : SimpleGraph (Fin n)) (S : EdgeSet600 n) : cleaned G S ≤ G :=
  (supported_le _).trans (kept_le ..)

theorem kept_pages (S : EdgeSet600 n) (z : Fin n) :
    z ∈ pages (kept G S) x y ↔ z ∈ pages G x y ∧ s(x,z) ∈ S ∧ s(y,z) ∈ S := by
  simp only [mem_pages,kept_edge]
  tauto

noncomputable def tested (G : SimpleGraph (Fin n)) (x y : Fin n) (all : Bool) :=
  demand (fun z => s(x,z)) (fun z => s(y,z)) (pages G x y) all

theorem tested_mean (hxy : G.Adj x y) (p : ℝ) (all : Bool) :
    sampleMean G.edgeFinset p (tested G x y all) =
      (if all then p^2 else 1-p^2)^(pages G x y).card := by
  apply demand_mean
  · intro z hz
    obtain ⟨ha,hb⟩ := mem_pages.mp hz
    exact ⟨mem_edgeFinset.mpr ha,mem_edgeFinset.mpr hb⟩
  · intro z hz
    have := hxy.ne
    simp only [Ne,Sym2.eq_iff]
    grind
  intro z hz t ht hn
  obtain ⟨hz₁,hz₂⟩ := mem_pages.mp hz
  obtain ⟨ht₁,ht₂⟩ := mem_pages.mp ht
  have := hz₁.ne
  have := hz₂.ne
  have := ht₁.ne
  have := ht₂.ne
  simp only [Ne,Sym2.eq_iff]
  grind

theorem tested_insert (G : SimpleGraph (Fin n)) (x y : Fin n) (all : Bool) (S : EdgeSet600 n) :
    tested G x y all (insert s(x,y) S) = tested G x y all S := by
  apply ignore_one
  intro z hz
  obtain ⟨ha,hb⟩ := mem_pages.mp hz
  have := ha.ne
  have := hb.ne
  simp only [Ne,Sym2.eq_iff]
  grind

theorem tested_none (G : SimpleGraph (Fin n)) (x y : Fin n) (S : EdgeSet600 n) :
    1 - tested G x y false S = if (pages (kept G S) x y).Nonempty then 1 else 0 := by
  have h : (∀ z ∈ pages G x y, (s(x,z) ∈ S ∧ s(y,z) ∈ S) ↔ false = true) ↔
      ¬ (pages (kept G S) x y).Nonempty := by
    simp only [Finset.Nonempty,kept_pages,Bool.false_eq_true,iff_false]
    grind
  unfold tested demand
  split_ifs <;> norm_num <;> grind

theorem tested_all (G : SimpleGraph (Fin n)) (x y : Fin n) (S : EdgeSet600 n) :
    tested G x y true S = if pages (kept G S) x y = pages G x y then 1 else 0 := by
  have h : (∀ z ∈ pages G x y, (s(x,z) ∈ S ∧ s(y,z) ∈ S) ↔ true = true) ↔
      pages (kept G S) x y = pages G x y := by
    constructor
    · intro h
      exact Subset.antisymm (pages_mono (kept_le ..)) fun z hz =>
        (kept_pages ..).mpr ⟨hz,(h z hz).mpr rfl⟩
    intro h z hz
    have hh : z ∈ pages (kept G S) x y := by rw [h]; exact hz
    exact iff_of_true ((kept_pages ..).mp hh).2 rfl
  unfold tested demand
  split_ifs <;> grind

theorem sampled_edge (hxy : G.Adj x y) (S : EdgeSet600 n) :
    (if s(x,y) ∈ (cleaned G S).edgeFinset then (1:ℝ) else 0) =
      if s(x,y) ∈ S then 1 - tested G x y false S else 0 := by
  have h : s(x,y) ∈ (cleaned G S).edgeFinset ↔ s(x,y) ∈ S ∧
      (pages (kept G S) x y).Nonempty := by
    rw [mem_edgeFinset]
    change (kept G S).Adj x y ∧ _ ↔ _
    rw [kept_edge]
    tauto
  rw [if_congr h rfl rfl,ite_and,tested_none]

theorem sampled_full (hg : Admissible G (r+1)) (hxy : G.Adj x y) (S : EdgeSet600 n) :
    (if s(x,y) ∈ fullSpines (cleaned G S) r then (1:ℝ) else 0) =
      if (pages G x y).card = r then
        (if s(x,y) ∈ S then tested G x y true S else 0) else 0 := by
  have h : s(x,y) ∈ fullSpines (cleaned G S) r ↔
      (pages G x y).card = r ∧ s(x,y) ∈ S ∧ pages (kept G S) x y = pages G x y := by
    rw [mem_fullSpines]
    constructor
    · rintro ⟨ha,hc⟩
      change (pages (supported (kept G S)) x y).card = r at hc
      rw [support_book ha] at hc
      have hh := pages_mono (a := x) (b := y) (kept_le G S)
      have := card_le_card hh
      have := (hg hxy).2
      exact ⟨by omega,(kept_edge S).mp ha.1 |>.2,eq_of_subset_of_card_le hh (by omega)⟩
    rintro ⟨hc,hs,hh⟩
    have ha : (supported (kept G S)).Adj x y :=
      ⟨(kept_edge S).mpr ⟨hxy,hs⟩,by rw [hh]; exact (hg hxy).1⟩
    exact ⟨ha,by rw [show cleaned G S = supported (kept G S) from rfl,support_book ha,hh,hc]⟩
  rw [if_congr h rfl rfl,ite_and,ite_and,tested_all]

end Erdos600.Structural

open Finset SimpleGraph
open scoped Classical

namespace Erdos600.Structural

variable {n r : ℕ} {G : SimpleGraph (Fin n)} {p : ℝ}

noncomputable def edgeProfit (G : SimpleGraph (Fin n)) (r : ℕ) (e : Sym2 (Fin n))
    (S : EdgeSet600 n) : ℝ :=
  (if e ∈ (cleaned G S).edgeFinset then 1 else 0) -
    2 * (if e ∈ fullSpines (cleaned G S) r then 1 else 0)

noncomputable def rate (p : ℝ) (r : ℕ) : ℝ :=
  min (p^3) (p * (1-(1-p^2)^r) - 2*p*(p^2)^r)

theorem expected_profit (hg : Admissible G (r+1)) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (e : Sym2 (Fin n)) (he : e ∈ G.edgeFinset) :
    rate p r ≤ sampleMean G.edgeFinset p (edgeProfit G r e) := by
  induction e using Sym2.ind with
  | h x y =>
    have hxy : G.Adj x y := mem_edgeFinset.mp he
    have hs : edgeProfit G r s(x,y) = fun S =>
        (if s(x,y) ∈ S then 1 - tested G x y false S else 0) -
        2 * (if (pages G x y).card = r then
          (if s(x,y) ∈ S then tested G x y true S else 0) else 0) := by
      funext S
      rw [edgeProfit,sampled_edge hxy,sampled_full hg hxy]
    rw [hs,sample_sub,sample_mul,sample_one he p (fun S => 1 - tested G x y false S)
      (by intro S; rw [tested_insert]),sample_sub,sample_const,tested_mean hxy]
    by_cases h : (pages G x y).card = r
    · simp only [h,↓reduceIte,Bool.false_eq_true]
      rw [sample_one he p (tested G x y true) (tested_insert G x y true),tested_mean hxy,h]
      simp only [↓reduceIte]
      exact (min_le_right ..).trans (by ring_nf; exact le_rfl)
    simp only [h,↓reduceIte,Bool.false_eq_true,sample_const,mul_zero,sub_zero]
    apply (min_le_left ..).trans
    have hi : p^2 ≤ 1 := by nlinarith
    have ht : 1 ≤ (pages G x y).card := card_pos.mpr (hg hxy).1
    have hh := pow_le_pow_of_le_one (sub_nonneg.mpr hi)
      (show 1-p^2 ≤ 1 by nlinarith) ht
    rw [pow_one] at hh
    nlinarith only [mul_le_mul_of_nonneg_left hh hp]

theorem total_profit (G : SimpleGraph (Fin n)) (r : ℕ) (S : EdgeSet600 n) :
    ∑ e ∈ G.edgeFinset, edgeProfit G r e S =
    ((cleaned G S).edgeFinset.card : ℝ) - 2*(fullSpines (cleaned G S) r).card := by
  have he := edgeFinset_mono (cleaned_le G S)
  have hf : fullSpines (cleaned G S) r ⊆ G.edgeFinset := (filter_subset ..).trans he
  unfold edgeProfit
  rw [sum_sub_distrib,← mul_sum,sum_boole,sum_boole,filter_mem_eq_inter,
    filter_mem_eq_inter,inter_eq_right.mpr he,inter_eq_right.mpr hf]

theorem sampled_bound (hr : 2 ≤ r) (hg : Admissible G (r+1)) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    rate p r * G.edgeFinset.card ≤ count n r := by
  have hh (S : EdgeSet600 n) (_ : S ⊆ G.edgeFinset) :
      ∑ e ∈ G.edgeFinset, edgeProfit G r e S ≤ count n r := by
    rw [total_profit,count_eq]
    have h := full_bound hr (show Admissible (cleaned G S) (r+1) from
      supported_admissible hg (kept_le ..))
    have ht : ((cleaned G S).edgeFinset.card : ℝ) + 1 ≤
        (eFunction n r : ℝ) + 2*(fullSpines (cleaned G S) r).card := by
      exact_mod_cast h
    linarith
  have hs := sample_mono hp hp' (X := G.edgeFinset)
    (f := fun S => ∑ e ∈ G.edgeFinset, edgeProfit G r e S) (g := fun _ => count n r) hh
  rw [sample_sum G.edgeFinset p G.edgeFinset (edgeProfit G r),sample_const] at hs
  have hi := sum_le_sum (expected_profit hg hp hp')
  rw [sum_const,nsmul_eq_mul,mul_comm] at hi
  exact hi.trans hs

theorem uniform_rate (n : ℕ) (hr : 2 ≤ r) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    rate p r * (eFunction n (r+1) : ℝ) ≤ eFunction n r := by
  obtain ⟨G,hg,he⟩ := extremizer n (r+1)
  have hh := sampled_bound hr hg hp hp'
  rw [count_eq] at hh
  have ht : rate p r ≤ 1 := (min_le_left ..).trans (pow_le_one₀ hp hp')
  rw [← he,Nat.cast_add,Nat.cast_one]
  linarith

end Erdos600.Structural

open Filter
open scoped Topology

namespace Erdos600.Structural

theorem rate_limit {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    Tendsto (rate p) atTop (𝓝 (p^3)) := by
  have h₁ : 0 < p^2 := by positivity
  have h₂ : p^2 < 1 := by nlinarith
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one h₁.le h₂
  have hu := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr h₂.le)
    (show 1-p^2 < 1 by linarith)
  have he : min (p^3) (p * (1-0) - 2*p*0) = p^3 := by
    apply min_eq_left
    nlinarith [mul_le_mul_of_nonneg_left h₂.le hp.le]
  have h := (tendsto_const_nhds (x := p^3)).min
    (((tendsto_const_nhds (x := (1:ℝ))).sub hu |>.const_mul p).sub (ht.const_mul (2*p)))
  rw [he] at h
  exact h

theorem ratio_uniform {c : ℝ} (hc : c < 1) :
    ∀ᶠ r in atTop, ∀ n : ℕ, c * (eFunction n (r+1) : ℝ) ≤ eFunction n r := by
  obtain ⟨p,hp,hp'⟩ := exists_between (show max 0 ((c+2)/3) < 1 by
    exact max_lt (by norm_num) (by linarith))
  obtain ⟨hp,hq⟩ := max_lt_iff.mp hp
  have hc' : c < p^3 := by
    nlinarith [mul_nonneg (show 0 ≤ p+2 by linarith) (sq_nonneg (p-1))]
  filter_upwards [eventually_ge_atTop 2,(rate_limit hp hp').eventually (Ioi_mem_nhds hc')]
    with r hr h
  intro n
  exact (mul_le_mul_of_nonneg_right (show c < rate p r from h).le (by positivity)).trans
    (uniform_rate n hr hp.le hp'.le)

theorem growing_ratio (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) (m : ℕ → ℕ) :
    Tendsto (fun n => (eFunction (m n) (s n + 1) : ℝ) / eFunction (m n) (s n)) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards with n
    have hp : (0 : ℝ) < eFunction (m n) (s n) := by exact_mod_cast threshold_pos ..
    exact ha.trans_le ((le_div_iff₀ hp).mpr (by
      rw [one_mul]; exact_mod_cast threshold_mono (Nat.le_succ (s n))))
  intro b hb
  obtain ⟨d,hd,hdb⟩ := exists_between hb
  have hd' : 0 < d := by linarith
  have hi : 1/d < 1 := (div_lt_iff₀ hd').mpr (by simpa using hd)
  filter_upwards [hs.eventually (ratio_uniform hi)] with n hn
  have hp : (0 : ℝ) < eFunction (m n) (s n) := by exact_mod_cast threshold_pos ..
  have h := hn (m n)
  rw [one_div,inv_mul_le_iff₀ hd'] at h
  exact ((div_le_iff₀ hp).mpr h).trans_lt hdb

end Erdos600.Structural

open Filter Finset
open scoped Topology

namespace Erdos600.Structural

theorem bounded_thresholds (h : ∀ r, 2 ≤ r → RatioLimit r) (s : ℕ)
    {b : ℝ} (hb : 1 < b) :
    ∀ᶠ n in atTop, ∀ r : ℕ, 2 ≤ r → r < s →
      (eFunction n (r+1) : ℝ) / eFunction n r < b := by
  induction s with
  | zero => exact Eventually.of_forall fun _ _ _ hr => (Nat.not_lt_zero _ hr).elim
  | succ s ih =>
    by_cases hs : 2 ≤ s
    · have hh : ∀ᶠ n in atTop, (eFunction n (s+1) : ℝ) / eFunction n s < b :=
        (h s hs).eventually (Iio_mem_nhds hb)
      filter_upwards [ih,hh] with n hn ht r hr hle
      rcases (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hle)) with hl | rfl
      · exact hn r hr hl
      exact ht
    exact Eventually.of_forall fun _ _ hr hle => by omega

theorem ratio_uniform_iff :
    (∀ r : ℕ, 2 ≤ r → Tendsto (fun n ↦
        (eFunction n (r+1) : ℝ) / (eFunction n r : ℝ)) atTop (𝓝 1)) ↔
    (∀ b : ℝ, 1 < b → ∀ᶠ n in atTop, ∀ r : ℕ, 2 ≤ r →
        (eFunction n (r+1) : ℝ) / eFunction n r < b) := by
  constructor
  · intro h b hb
    obtain ⟨d,hd,hdb⟩ := exists_between hb
    have hd' : 0 < d := by linarith
    have hi : 1/d < 1 := (div_lt_iff₀ hd').mpr (by simpa using hd)
    obtain ⟨s,hs⟩ := eventually_atTop.1 (ratio_uniform hi)
    filter_upwards [bounded_thresholds h s hb] with n hn r hr
    rcases lt_or_ge r s with hlt | hge
    · exact hn r hr hlt
    have hp : (0 : ℝ) < eFunction n r := by exact_mod_cast threshold_pos n r
    have hh := hs r hge n
    rw [one_div,inv_mul_le_iff₀ hd'] at hh
    exact ((div_le_iff₀ hp).mpr hh).trans_lt hdb
  intro h r hr
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards with n
    have hp : (0 : ℝ) < eFunction n r := by exact_mod_cast threshold_pos n r
    exact ha.trans_le ((le_div_iff₀ hp).mpr (by
      rw [one_mul]; exact_mod_cast threshold_mono (Nat.le_succ r)))
  intro b hb
  filter_upwards [h b hb] with n hn
  exact hn r hr

end Erdos600.Structural

/-! ## Installing a graph on many pairs with few common neighbors -/

open Finset Filter SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

variable {n r k : ℕ} {G H K : SimpleGraph (Fin n)} {x y z : Fin n} {S : Finset (Fin n)}

def SeparateEdges (H K : SimpleGraph (Fin n)) : Prop :=
  ∀ ⦃a b⦄, K.Adj a b → ¬ H.Adj a b ∧ pages H a b = ∅

theorem SeparateEdges.old (hs : SeparateEdges H K) (hk : SeparateEdges K H)
    (h : H.Adj x y) : pages (H ⊔ K) x y = pages H x y := by
  ext w
  simp only [mem_pages,sup_adj]
  constructor
  · rintro ⟨hx|hx,hy|hy⟩
    · exact ⟨hx,hy⟩
    · have h₁ : x ∈ pages H y w := mem_pages.mpr ⟨h.symm,hx.symm⟩
      simp [(hs hy).2] at h₁
    · have h₁ : y ∈ pages H x w := mem_pages.mpr ⟨h,hy.symm⟩
      simp [(hs hx).2] at h₁
    · have h₁ : w ∈ pages K x y := mem_pages.mpr ⟨hx,hy⟩
      simp [(hk h).2] at h₁
  exact fun h => ⟨Or.inl h.1,Or.inl h.2⟩

theorem joined_count (hh : Admissible H r) (hk : Admissible K 2) (hr : 2 ≤ r)
    (hs : SeparateEdges H K) (ht : SeparateEdges K H) :
    H.edgeFinset.card + K.edgeFinset.card < eFunction n r := by
  have ha : Admissible (H ⊔ K) r := by
    intro x y he
    rcases he with h | h
    · rw [hs.old ht h]
      exact hh h
    rw [sup_comm,ht.old hs h]
    exact ⟨(hk h).1,(hk h).2.trans_le hr⟩
  have hd : Disjoint H.edgeFinset K.edgeFinset := by
    refine Finset.disjoint_left.mpr ?_
    intro e
    induction e using Sym2.ind with
    | h a b => exact fun hh hk => (hs (mem_edgeFinset.mp hk)).1 (mem_edgeFinset.mp hh)
  have he : (H ⊔ K).edgeFinset = H.edgeFinset ∪ K.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | h a b => simp
  rw [← card_union_of_disjoint hd,← he]
  convert! ha.lt_threshold using 2; congr 1; exact Subsingleton.elim _ _

def shallow (G : SimpleGraph (Fin n)) (r : ℕ) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ¬ G.Adj a b ∧ (pages G a b).card ≤ r+1
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm,fun he => h.2.1 he.symm,by rw [pages_swap]; exact h.2.2⟩
  loopless := by constructor; intro x h; exact h.1 rfl

noncomputable def clearEdges (G : SimpleGraph (Fin n)) (r : ℕ) (S : Finset (Fin n)) (z : Fin n) :=
  S.biUnion fun x => cut x (pages G x z ∪ localTips G r x z)

theorem clear_subset (G : SimpleGraph (Fin n)) (r : ℕ) (S : Finset (Fin n)) (z : Fin n) :
    clearEdges G r S z ⊆ G.edgeFinset := by
  apply biUnion_subset.mpr
  intro x _
  apply cut_subset
  intro t ht
  apply (G.mem_neighborFinset ..).mpr
  rcases mem_union.mp ht with h | h
  · exact (mem_pages.mp h).1
  obtain ⟨y,_,hy⟩ := mem_biUnion.mp h
  exact (mem_pages.mp hy).1

theorem clear_size (hg : Admissible G r) (he : G.edgeFinset.card + 1 = eFunction n r)
    (hgap : eFunction n (r+1) < eFunction n r + k) (hs : S ⊆ G.neighborFinset z) :
    (clearEdges G r S z).card ≤ S.card*(r+closureSize r k r) := by
  apply union_bound
  intro a ha
  have h := ((G.mem_neighborFinset ..).mp (hs ha)).symm
  exact card_image_le.trans ((card_union_le ..).trans
    (Nat.add_le_add (hg h).2.le (local_tips_bound hg he hgap h)))

theorem clear_inside (hs : S ⊆ G.neighborFinset z) (hx : x ∈ S) (hy : y ∈ S) :
    ¬ (repaired G (clearEdges G r S z)).Adj x y := by
  intro h
  have h' := repaired_le _ _ h
  exact (deleteEdges_adj.mp h.1).2 (mem_biUnion.mpr ⟨x,hx,mem_image.mpr
    ⟨y,mem_union_left _ (mem_pages.mpr ⟨h',(G.mem_neighborFinset ..).mp (hs hy)⟩),rfl⟩⟩)

theorem clear_pages (hs : S ⊆ G.neighborFinset z) (hx : x ∈ S) (hy : y ∈ S)
    (hl : (shallow G r).Adj x y) :
    pages (repaired G (clearEdges G r S z)) x y = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  have hh : t ∈ localTips G r x z := mem_biUnion.mpr
    ⟨y,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset ..).mp (hs hy),hl⟩,
      pages_mono (repaired_le ..) ht⟩
  exact (deleteEdges_adj.mp (mem_pages.mp ht).1.1).2 (mem_biUnion.mpr
    ⟨x,hx,mem_image.mpr ⟨t,mem_union_right _ hh,rfl⟩⟩)

theorem local_pattern_bound (hg : Admissible G r) (hr : 2 ≤ r)
    (he : G.edgeFinset.card + 1 = eFunction n r)
    (hgap : eFunction n (r+1) < eFunction n r + k) (hs : S ⊆ G.neighborFinset z)
    (hk : Admissible K 2)
    (hw : ∀ ⦃a b⦄, K.Adj a b → a ∈ S ∧ b ∈ S ∧ (shallow G r).Adj a b) :
    K.edgeFinset.card ≤ S.card * ((r+closureSize r k r)*(2*r-1)) := by
  let F := clearEdges G r S z
  let H := repaired G F
  have hh : Admissible H r := supported_admissible hg (deleteEdges_le _)
  have ht : SeparateEdges H K := by
    intro a b hab
    obtain ⟨ha,hb,h⟩ := hw hab
    exact ⟨clear_inside hs ha hb,clear_pages hs ha hb h⟩
  have ht' : SeparateEdges K H := by
    intro a b hab
    refine ⟨fun h => (ht h).1 hab,eq_empty_iff_forall_notMem.mpr ?_⟩
    intro t ht
    obtain ⟨ha,hb⟩ := mem_pages.mp ht
    exact clear_inside hs (r := r) (hw ha).1 (hw hb).1 hab
  have h₁ := joined_count hh hk hr ht ht'
  have h₂ : G.edgeFinset.card ≤ H.edgeFinset.card + F.card*(2*r-1) :=
    exact_repair_cost hg F (clear_subset ..)
  have h₃ : F.card*(2*r-1) ≤ _ := Nat.mul_le_mul_right (2*r-1) (clear_size hg he hgap hs)
  rw [mul_assoc] at h₃
  omega

end Erdos600.Structural


open Finset Filter SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

open SimpleGraph.TripartiteFromTriangles

abbrev Parts (m : ℕ) := Fin m ⊕ Fin (2*m) ⊕ Fin (3*m)

def partLabel {m : ℕ} : Parts m → Fin 3 × Fin (3*m)
  | .inl a => (0,Fin.castLE (by omega) a)
  | .inr (.inl b) => (1,Fin.castLE (by omega) b)
  | .inr (.inr c) => (2,c)

def partEmbedding (m : ℕ) : Parts m ↪ Fin 3 × Fin (3*m) where
  toFun := partLabel
  inj' := by
    rintro (a|b|c) (d|e|f) <;> simp [partLabel,Fin.ext_iff]

theorem part_across {m : ℕ} {t : Finset (Fin m × Fin (2*m) × Fin (3*m))} {a b : Parts m}
    (h : (graph t).Adj a b) : (partEmbedding m a).1 ≠ (partEmbedding m b).1 := by
  change Rel t a b at h
  change (partLabel a).1 ≠ (partLabel b).1
  cases h <;> simp [partLabel,Sum3.in₀,Sum3.in₁,Sum3.in₂]

end Erdos600.Structural

open Finset Filter SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

open SimpleGraph.TripartiteFromTriangles

variable {n m r k : ℕ} {G : SimpleGraph (Fin n)} {z : Fin n} {S : Finset (Fin n)}

def patternCost (r k : ℕ) := (r+closureSize r k r)*(2*r-1)

theorem no_three_parts (hg : Admissible G r) (hr : 2 ≤ r)
    (he : G.edgeFinset.card + 1 = eFunction n r)
    (hgap : eFunction n (r+1) < eFunction n r + k)
    (f : Fin 3 × Fin (3*m) ↪ Fin n)
    (hz : ∀ a, G.Adj z (f a))
    (hf : ∀ a b, a.1 ≠ b.1 → (shallow G r).Adj (f a) (f b)) :
    3*m*rothNumberNat m ≤ (6*m)*patternCost r k := by
  obtain ⟨t,ht,hc⟩ := roth_pattern m
  let e := (partEmbedding m).trans f
  let K := (graph t).map e
  let S := univ.map e
  have hs : S ⊆ G.neighborFinset z := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    exact (G.mem_neighborFinset ..).mpr (hz _)
  have hk : Admissible K 2 := linear_pages (ht.map e)
  have hw : ∀ ⦃a b⦄, K.Adj a b → a ∈ S ∧ b ∈ S ∧ (shallow G r).Adj a b := by
    intro a b hab
    obtain ⟨u,v,huv,rfl,rfl⟩ := (map_adj ..).mp hab
    exact ⟨Finset.mem_map.mpr ⟨u,mem_univ _,rfl⟩,Finset.mem_map.mpr ⟨v,mem_univ _,rfl⟩,
      hf _ _ (part_across huv)⟩
  have hl := local_pattern_bound hg hr he hgap hs hk hw
  have hK : 3*m*rothNumberNat m = K.edgeFinset.card := by
    change 3*m*rothNumberNat m = ((graph t).map e).edgeFinset.card
    rw [card_edgeFinset_map,hc]
  have hS : S.card = 6*m := by simp [S,Parts]; omega
  rw [hS] at hl
  rw [hK]
  convert! hl using 2; congr 1; exact Subsingleton.elim _ _

theorem choose_pattern (r k : ℕ) :
    ∃ m : ℕ, (6*m)*patternCost r k < 3*m*rothNumberNat m := by
  obtain ⟨m,hm,hp⟩ := ((large_roth 1 (show (0:ℝ) < 2*(patternCost r k:ℝ)+1 by positivity)).and
    (eventually_gt_atTop 0)).exists
  have hh : (2*patternCost r k+1)*m^2 < m*(m*rothNumberNat m) := by
    rw [pow_one] at hm
    exact_mod_cast hm
  have ht : (2*patternCost r k+1)*m < m*rothNumberNat m := by
    have he : m*((2*patternCost r k+1)*m) < m*(m*rothNumberNat m) := by
      convert! hh using 1; ring
    exact Nat.lt_of_mul_lt_mul_left he
  exact ⟨m,by nlinarith⟩

end Erdos600.Structural

open Finset SimpleGraph Filter
open scoped Classical Topology

namespace Erdos600.Structural

variable {n m r k : ℕ} {G : SimpleGraph (Fin n)} {z x : Fin n} {S : Finset (Fin n)}

theorem small_row (r k : ℕ) (hr : 2 ≤ r) {δ : ℝ} (hd : 0 < δ) :
    ∃ N : ℕ, ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {z : Fin n} {S : Finset (Fin n)},
    Admissible G r → G.edgeFinset.card + 1 = eFunction n r →
    eFunction n (r+1) < eFunction n r + k → S ⊆ G.neighborFinset z → S.Nonempty →
    ∃ x ∈ S, ((nbr (shallow G r) S x).card : ℝ) ≤ (1/2+δ)*S.card + N := by
  obtain ⟨m,hm⟩ := choose_pattern r k
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (eventually_completeEquipartiteGraph_isContained_of_minDegree hd 2 (3*m))
  refine ⟨N,?_⟩
  intro n G z S hg he hgap hs hne
  by_cases hn : S.card < N
  · obtain ⟨x,hx⟩ := hne
    refine ⟨x,hx,?_⟩
    have hh : ((nbr (shallow G r) S x).card : ℝ) ≤ N := by
      exact_mod_cast (card_le_card (show nbr (shallow G r) S x ⊆ S from filter_subset ..)).trans hn.le
    exact hh.trans (le_add_of_nonneg_left (by positivity))
  let e : Fin S.card ≃ ↥S := Fintype.equivOfCardEq (by simp)
  let f : Fin S.card ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hf (x : Fin S.card) : f x ∈ S := (e x).property
  let L := (shallow G r).comap f
  have : Nonempty (Fin S.card) := Fin.pos_iff_nonempty.mp (card_pos.mpr hne)
  obtain ⟨i,hi⟩ := L.exists_minimal_degree_vertex
  have hcard : (nbr (shallow G r) S (f i)).card = L.degree i := by
    have hh : nbr (shallow G r) S (f i) = (L.neighborFinset i).map f := by
      ext a
      rw [mem_nbr,Finset.mem_map]
      constructor
      · rintro ⟨ha,h⟩
        obtain ⟨j,hj⟩ := e.surjective ⟨a,ha⟩
        have hja : f j = a := congrArg Subtype.val hj
        refine ⟨j,(L.mem_neighborFinset ..).mpr ?_,hja⟩
        change (shallow G r).Adj (f i) (f j)
        rwa [hja]
      rintro ⟨j,hj,rfl⟩
      exact ⟨hf j,(L.mem_neighborFinset ..).mp hj⟩
    rw [hh,card_map,card_neighborFinset_eq_degree]
  refine ⟨f i,hf i,?_⟩
  rw [hcard,← hi]
  by_contra! h
  have hl : (1 - 1 / (↑(2:ℕ) : ℝ) + δ) * S.card ≤ (L.minDegree : ℝ) := by
    norm_num
    linarith [Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨g⟩ := hN _ (Nat.le_of_not_gt hn) (G := L) hl
  have hb : ∀ a, G.Adj z ((g.toEmbedding.trans f) a) := fun _ =>
    (G.mem_neighborFinset ..).mp (hs (hf _))
  apply hm.not_ge
  apply no_three_parts hg hr he hgap (g.toEmbedding.trans f) hb
  intro a b hab
  have ha : (completeEquipartiteGraph (2+1) (3*m)).Adj a b := hab
  exact g.toHom.map_adj ha

theorem row_remove (G : SimpleGraph (Fin n)) (hx : x ∈ S) :
    (mass G S S : ℝ) = mass G (S.erase x) (S.erase x) + 2*((nbr G S x).card : ℝ) := by
  have he (A : Finset (Fin n)) :
      mass G (S.erase x) A + mass G {x} A = mass G S A := by
    unfold mass
    rw [sum_singleton]
    exact sum_erase_add _ _ hx
  have h₁ := he S
  have h₂ := he (S.erase x)
  have h₃ := he {x}
  rw [mass_swap G S (S.erase x),mass_swap G {x} (S.erase x)] at h₂
  rw [mass_swap G S {x},show mass G {x} {x} = 0 by simp [mass,entry]] at h₃
  have hh : mass G S S = mass G (S.erase x) (S.erase x) + 2*mass G {x} S := by omega
  rw [hh,mass_row G {x} S,sum_singleton]
  push_cast
  rfl

theorem row_density (G : SimpleGraph (Fin n)) {q c : ℝ} (S : Finset (Fin n))
    (h : ∀ T ⊆ S, T.Nonempty → ∃ x ∈ T, ((nbr G T x).card : ℝ) ≤ q*T.card + c) :
    (mass G S S : ℝ) ≤ q*S.card^2 + (2*c+q)*S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨x,hx,hb⟩ := h S Subset.rfl hn
      have hh := ih _ (erase_ssubset hx) (fun T hs => h T (hs.trans (erase_subset ..)))
      have hc : ((S.erase x).card : ℝ) + 1 = S.card := by exact_mod_cast card_erase_add_one hx
      rw [row_remove G hx,← hc]
      rw [← hc] at hb
      linarith only [hh,hb]
    rw [not_nonempty_iff_eq_empty.mp hn]
    simp [mass]

end Erdos600.Structural

open Finset SimpleGraph Filter
open scoped Classical Topology

namespace Erdos600.Structural

variable {n r k : ℕ} {G : SimpleGraph (Fin n)} {z x : Fin n} {S : Finset (Fin n)}

noncomputable def deepPairs (G : SimpleGraph (Fin n)) (r : ℕ) (S : Finset (Fin n)) :=
  ∑ x ∈ S, (S.filter fun y => x ≠ y ∧ ¬ G.Adj x y ∧ r+1 < (pages G x y).card).card

theorem deep_sum (hg : Admissible G r) (hs : S ⊆ G.neighborFinset z) :
    (S.card : ℝ)^2 ≤ (mass (shallow G r) S S : ℝ) + deepPairs G r S + S.card*(r+1 : ℝ) := by
  have hh (x) (hx : x ∈ S) : S.card ≤
      (S.filter ((shallow G r).Adj x)).card +
      (S.filter fun y => x ≠ y ∧ ¬ G.Adj x y ∧ r+1 < (pages G x y).card).card + (r+1) := by
    have hu : S ⊆ (S.filter ((shallow G r).Adj x) ∪
        S.filter (fun y => x ≠ y ∧ ¬ G.Adj x y ∧ r+1 < (pages G x y).card)) ∪
        insert x (pages G x z) := by
      intro y hy
      by_cases he : x = y
      · exact mem_union_right _ (mem_insert.mpr (.inl he.symm))
      by_cases ha : G.Adj x y
      · exact mem_union_right _ (mem_insert_of_mem
          (mem_pages.mpr ⟨ha,(G.mem_neighborFinset ..).mp (hs hy)⟩))
      apply mem_union_left
      rcases le_or_gt (pages G x y).card (r+1) with hl | hl
      · exact mem_union_left _ (mem_filter.mpr ⟨hy,he,ha,hl⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hy,he,ha,hl⟩)
    have h₁ := (hg ((G.mem_neighborFinset ..).mp (hs hx)).symm).2
    exact (card_le_card hu).trans ((card_union_le ..).trans (Nat.add_le_add (card_union_le ..)
      ((card_insert_le ..).trans (Nat.add_le_add_right h₁.le _))))
  have ht := sum_le_sum hh
  rw [sum_const,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,smul_eq_mul] at ht
  rw [mass_row,sq]
  unfold deepPairs
  exact_mod_cast ht

theorem deep_neighborhoods (r k : ℕ) (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {z : Fin n} {S : Finset (Fin n)},
    Admissible G r → G.edgeFinset.card + 1 = eFunction n r →
    eFunction n (r+1) < eFunction n r + k → S ⊆ G.neighborFinset z → M ≤ S.card →
    (1/2-ε)*(S.card:ℝ)^2 ≤ deepPairs G r S := by
  obtain ⟨N,hN⟩ := small_row r k hr (half_pos hε)
  let q := (1:ℝ)/2+ε/2
  obtain ⟨M,hM⟩ := exists_nat_gt ((2*N+q+(r+1))/(ε/2))
  refine ⟨M,?_⟩
  intro n G z S hg he hgap hs hcard
  have hl := row_density (shallow G r) (q := q) (c := N) S
    (fun T ht hn => hN hg he hgap (ht.trans hs) hn)
  have hc : 2*(N:ℝ)+q+(r+1) ≤ (S.card:ℝ)*(ε/2) :=
    (div_le_iff₀ (half_pos hε)).mp (hM.le.trans (by exact_mod_cast hcard))
  have hi := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) S.card)
  have hp := deep_sum hg hs
  unfold q at hl hi
  linarith only [hl,hi,hp]

end Erdos600.Structural

open Finset SimpleGraph Filter
open scoped Classical Topology

namespace Erdos600.Structural

theorem divergence_of_neighborhoods (r : ℕ) (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ M : ℕ, ∀ᶠ n in atTop, ∃ G : SimpleGraph (Fin n), Admissible G r ∧
      G.edgeFinset.card + 1 = eFunction n r ∧ ∃ (z : Fin n) (S : Finset (Fin n)),
        S ⊆ G.neighborFinset z ∧ M ≤ S.card ∧
        (deepPairs G r S : ℝ) < (1/2-ε)*(S.card:ℝ)^2) :
    Tendsto (fun n ↦ (eFunction n (r+1) : ℝ) - (eFunction n r : ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨k,hk⟩ := exists_nat_gt b
  obtain ⟨M,hM⟩ := deep_neighborhoods r k hr hε
  filter_upwards [h M] with n hn
  obtain ⟨G,hg,he,z,S,hs,hc,hd⟩ := hn
  have hh : eFunction n r + k ≤ eFunction n (r+1) := by
    by_contra! hgap
    exact hd.not_ge (hM hg he hgap hs hc)
  have ht : (eFunction n r : ℝ) + k ≤ eFunction n (r+1) := by exact_mod_cast hh
  linarith

end Erdos600.Structural

/-! ## Packing independent lists of witnesses at each endpoint -/

open Finset Filter SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

variable {n r k : ℕ} {G K : SimpleGraph (Fin n)} {x z : Fin n} {S : Finset (Fin n)}

theorem step_scale (r k s t : ℕ) :
    stepSize r k (s*(t+1)) ≤ stepSize r k s * (t+1) := by
  unfold stepSize
  dsimp only
  generalize 2*r-1 = w
  ring_nf
  omega

theorem list_step (hg : Admissible G r) (he : G.edgeFinset.card + 1 = eFunction n r)
    (hgap : eFunction n (r+1) < eFunction n r + k) (x z : Fin n) (P : Finset (Fin n)) (i : ℕ) :
    ∃ V, P ∩ G.neighborFinset x ⊆ V ∧ V ⊆ G.neighborFinset x ∧ V.card ≤ closureSize r k i * (P.card+1) ∧
      ∀ y, G.Adj z y → x ≠ y → ¬ G.Adj x y → (pages G x y \ P).card ≤ r →
        (pages G x y \ V).card ≤ r-i := by
  induction i with
  | zero =>
    refine ⟨P ∩ G.neighborFinset x, Subset.rfl, inter_subset_right,
      (card_le_card inter_subset_left).trans (by simp [closureSize]),?_⟩
    intro y _ _ _ hc
    apply le_trans (card_le_card _) hc
    intro w hw
    obtain ⟨h,h'⟩ := mem_sdiff.mp hw
    exact mem_sdiff.mpr ⟨h,fun hp => h' (mem_inter.mpr
      ⟨hp,(G.mem_neighborFinset ..).mpr (mem_pages.mp h).1⟩)⟩
  | succ i ih =>
    obtain ⟨U,hpu,hu,hc,hp⟩ := ih
    obtain ⟨V,hsv,hv,hbound,hh⟩ := step_bound hg he hgap hu z _ hc
    refine ⟨V,hpu.trans hsv,hv,hbound.trans (step_scale ..),?_⟩
    intro y hzy hne hn hcard
    have ha := hp y hzy hne hn hcard
    have hsub : pages G x y \ V ⊆ pages G x y \ U := sdiff_subset_sdiff (Subset.refl _) hsv
    by_cases h : (pages G x y \ U).Nonempty
    · obtain ⟨a,ha',hav⟩ := hh y hzy hne hn (ha.trans (Nat.sub_le ..)) h
      have ht := card_lt_card (show pages G x y \ V ⊂ pages G x y \ U from
        ⟨hsub,fun hback => (mem_sdiff.mp (hback ha')).2 hav⟩)
      omega
    rw [← card_pos] at h
    have := card_le_card hsub
    omega

theorem prepare_rows (hg : Admissible G r) (he : G.edgeFinset.card + 1 = eFunction n r)
    (hgap : eFunction n (r+1) < eFunction n r + k) (hs : S ⊆ G.neighborFinset z)
    (P : Fin n → Finset (Fin n)) :
    ∃ F : Finset (Sym2 (Fin n)), F ⊆ G.edgeFinset ∧
      F.card ≤ ∑ a ∈ S, (r + closureSize r k r * ((P a).card+1)) ∧
      (∀ a ∈ S, ∀ b ∈ S, ¬ (repaired G F).Adj a b) ∧
      (∀ a ∈ S, ∀ b ∈ P a, ¬ (repaired G F).Adj a b) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ G.Adj a b → (pages G a b \ P a).card ≤ r →
        pages (repaired G F) a b = ∅ := by
  choose V hpv hv hc hp using fun x => list_step hg he hgap x z (P x) r
  let F := S.biUnion fun a => cut a (pages G a z ∪ V a)
  refine ⟨F,?_,?_,?_,?_,?_⟩
  · apply biUnion_subset.mpr
    intro a _
    exact cut_subset (union_subset (fun t ht =>
      (G.mem_neighborFinset ..).mpr (mem_pages.mp ht).1) (hv a))
  · refine (card_biUnion_le ..).trans (sum_le_sum ?_)
    intro a ha
    have h := ((G.mem_neighborFinset ..).mp (hs ha)).symm
    exact card_image_le.trans ((card_union_le ..).trans (Nat.add_le_add (hg h).2.le (hc a)))
  · intro a ha b hb h
    have h' := repaired_le _ _ h
    exact (deleteEdges_adj.mp h.1).2 (mem_biUnion.mpr ⟨a,ha,mem_image.mpr
      ⟨b,mem_union_left _ (mem_pages.mpr ⟨h',(G.mem_neighborFinset ..).mp (hs hb)⟩),rfl⟩⟩)
  · intro a ha b hb h
    have h' := (G.mem_neighborFinset ..).mpr (repaired_le _ _ h)
    exact (deleteEdges_adj.mp h.1).2 (mem_biUnion.mpr ⟨a,ha,mem_image.mpr
      ⟨b,mem_union_right _ (hpv a (mem_inter.mpr ⟨hb,h'⟩)),rfl⟩⟩)
  · intro a ha b hb hne hn hl
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    have hh := hp a b ((G.mem_neighborFinset ..).mp (hs hb)) hne hn hl
    have hv' : t ∈ V a := by
      by_contra ht'
      have := card_pos.mpr (show (pages G a b \ V a).Nonempty from
        ⟨t,mem_sdiff.mpr ⟨pages_mono (repaired_le ..) ht,ht'⟩⟩)
      omega
    exact (deleteEdges_adj.mp (mem_pages.mp ht).1.1).2 (mem_biUnion.mpr
      ⟨a,ha,mem_image.mpr ⟨t,mem_union_right _ hv',rfl⟩⟩)


theorem list_bound (hg : Admissible G r) (hr : 2 ≤ r)
    (he : G.edgeFinset.card + 1 = eFunction n r)
    (hgap : eFunction n (r+1) < eFunction n r + k) (hs : S ⊆ G.neighborFinset z)
    (hk : Admissible K 2) (P : Fin n → Finset (Fin n))
    {D : Finset (Sym2 (Fin n))} (hd : D ⊆ K.edgeFinset)
    (hw : ∀ ⦃a b⦄, K.Adj a b → s(a,b) ∉ D → a ∈ S ∧ b ∈ S ∧ ¬ G.Adj a b ∧
        ((pages G a b \ P a).card ≤ r ∨ (pages G b a \ P b).card ≤ r ∨
          ∀ t ∈ pages G a b, t ∈ P a ∨ t ∈ P b)) :
    K.edgeFinset.card ≤ (∑ a ∈ S, (r + closureSize r k r * ((P a).card+1)))*(2*r-1) +
      D.card*3 := by
  obtain ⟨F,hF,hc,hi,hu,hp⟩ := prepare_rows hg he hgap hs P
  let H := repaired G F
  let L := repaired K D
  have hh : Admissible H r := supported_admissible hg (deleteEdges_le _)
  have hl : Admissible L 2 := supported_admissible hk (deleteEdges_le _)
  have hL : ∀ ⦃a b⦄, L.Adj a b → a ∈ S ∧ b ∈ S ∧ pages H a b = ∅ := by
    intro a b hab
    obtain ⟨ha,hb,hn,h⟩ := hw (repaired_le K D hab) (deleteEdges_adj.mp hab.1).2
    refine ⟨ha,hb,?_⟩
    rcases h with h | h | h
    · exact hp a ha b hb hab.ne hn h
    · rw [pages_swap]
      exact hp b hb a ha hab.ne.symm (fun h => hn h.symm) h
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    rcases h t (pages_mono (repaired_le ..) ht) with hh | hh
    · exact hu a ha t hh (mem_pages.mp ht).1
    exact hu b hb t hh (mem_pages.mp ht).2
  have ht : SeparateEdges H L := by
    intro a b hab
    obtain ⟨ha,hb,h⟩ := hL hab
    exact ⟨hi _ ha _ hb,h⟩
  have ht' : SeparateEdges L H := by
    intro a b hab
    refine ⟨fun h => (ht h).1 hab,eq_empty_iff_forall_notMem.mpr ?_⟩
    intro t ht
    obtain ⟨ha,hb⟩ := mem_pages.mp ht
    exact hi _ (hL ha).1 _ (hL hb).1 hab
  have h₁ := joined_count hh hl hr ht ht'
  have h₂ : G.edgeFinset.card ≤ H.edgeFinset.card + F.card*(2*r-1) :=
    exact_repair_cost hg F hF
  have h₃ : K.edgeFinset.card ≤ L.edgeFinset.card + D.card*3 :=
    exact_repair_cost hk D hd
  have h₄ := Nat.mul_le_mul_right (2*r-1) hc
  omega

noncomputable def growRow (P : Fin n → Finset (Fin n)) (x : Fin n) (U : Finset (Fin n)) :=
  fun a => if a = x then P a ∪ U else P a

theorem grow_size (P : Fin n → Finset (Fin n)) (x : Fin n) (U : Finset (Fin n))
    (S : Finset (Fin n)) :
    ∑ a ∈ S, (growRow P x U a).card ≤ (∑ a ∈ S, (P a).card) + U.card := by
  have h : ∑ a ∈ S, (growRow P x U a).card ≤
      ∑ a ∈ S, ((P a).card + if a = x then U.card else 0) := by
    apply sum_le_sum
    intro a _
    by_cases he : a = x
    · simpa [growRow,he] using card_union_le (P x) U
    simp [growRow,he]
  refine h.trans ?_
  rw [sum_add_distrib,sum_ite_eq']
  split <;> omega

/-- Each new edge uses r+1 unused common neighbors at each endpoint.
The lists must include at least one common choice. -/
inductive WitnessPacking (G : SimpleGraph (Fin n)) (r : ℕ) :
    Finset (Sym2 (Fin n)) → (Fin n → Finset (Fin n)) → Prop
  | empty : WitnessPacking G r ∅ (fun _ => ∅)
  | add {D P a b U V} : WitnessPacking G r D P → a ≠ b → ¬ G.Adj a b → s(a,b) ∉ D →
      U ⊆ pages G a b \ P a → U.card = r+1 → V ⊆ pages G b a \ P b → V.card = r+1 →
      (∃ t ∈ U, t ∈ V) → WitnessPacking G r (insert s(a,b) D) (growRow (growRow P a U) b V)

theorem WitnessPacking.cost {D P} (h : WitnessPacking G r D P) (S : Finset (Fin n)) :
    ∑ a ∈ S, (P a).card ≤ D.card * (2*(r+1)) := by
  induction h with
  | empty => simp
  | @add D P a b U V h _ _ hd _ hu _ hv _ ih =>
    have h₁ := grow_size P a U S
    have h₂ := grow_size (growRow P a U) b V S
    rw [card_insert_of_notMem hd,add_mul,one_mul]
    omega


theorem pick_through {A : Finset (Fin n)} {t : Fin n} (ht : t ∈ A) (h : r < A.card) :
    ∃ U ⊆ A, U.card = r+1 ∧ t ∈ U := by
  have hc := card_erase_add_one ht
  obtain ⟨B,hb,hc'⟩ := exists_subset_card_eq (show r ≤ (A.erase t).card by omega)
  have hn : t ∉ B := fun h => notMem_erase t A (hb h)
  exact ⟨insert t B,insert_subset ht (hb.trans (erase_subset ..)), by
    rw [card_insert_of_notMem hn,hc'], mem_insert_self ..⟩

theorem pattern_packing (hg : Admissible G r) (hr : 2 ≤ r)
    (he : G.edgeFinset.card + 1 = eFunction n r)
    (hgap : eFunction n (r+1) < eFunction n r + k) (hs : S ⊆ G.neighborFinset z)
    (hk : Admissible K 2) (hw : ∀ ⦃a b⦄, K.Adj a b → a ∈ S ∧ b ∈ S ∧ ¬ G.Adj a b) :
    ∃ D ⊆ K.edgeFinset, (∃ P, WitnessPacking G r D P) ∧ K.edgeFinset.card ≤
      (S.card*r + closureSize r k r * (D.card*(2*(r+1))+S.card))*(2*r-1) + D.card*3 := by
  let A := K.edgeFinset.powerset.filter fun D => ∃ P, WitnessPacking G r D P
  obtain ⟨D,hD,hm⟩ := exists_max_image A Finset.card (show A.Nonempty from
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),_,WitnessPacking.empty⟩⟩)
  obtain ⟨hd,P,hP⟩ := mem_filter.mp hD
  have hd' := mem_powerset.mp hd
  refine ⟨D,hd',⟨P,hP⟩,?_⟩
  have h : K.edgeFinset.card ≤
      (∑ a ∈ S, (r + closureSize r k r * ((P a).card+1)))*(2*r-1) + D.card*3 := by
    refine list_bound hg hr he hgap hs hk P hd' ?_
    intro a b hab hn
    obtain ⟨ha,hb,hg'⟩ := hw hab
    refine ⟨ha,hb,hg',?_⟩
    by_contra! h
    obtain ⟨h₁,h₂,t,ht,hta,htb⟩ := h
    obtain ⟨U,hu,huc,hut⟩ := pick_through (mem_sdiff.mpr ⟨ht,hta⟩) h₁
    rw [pages_swap] at ht
    obtain ⟨V,hv,hvc,hvt⟩ := pick_through (mem_sdiff.mpr ⟨ht,htb⟩) h₂
    have h' := hm (insert s(a,b) D) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset (mem_edgeFinset.mpr hab) hd'),
        _,hP.add hab.ne hg' hn hu huc hv hvc ⟨t,hut,hvt⟩⟩)
    rw [card_insert_of_notMem hn] at h'
    omega
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_one] at h
  have hp := hP.cost S
  exact h.trans (by gcongr <;> simp)

end Erdos600.Structural

open Finset Filter SimpleGraph
open scoped Classical Topology

namespace Erdos600.Structural

open SimpleGraph.TripartiteFromTriangles

variable {n r k : ℕ} {G : SimpleGraph (Fin n)} {z : Fin n} {S : Finset (Fin n)}

def perVertex (r k : ℕ) := (r+closureSize r k r)*(2*r-1)

def perPair (r k : ℕ) := closureSize r k r*(2*(r+1))*(2*r-1)+3

theorem pack_inside {K : SimpleGraph (Fin n)} (hg : Admissible G r) (hr : 2 ≤ r)
    (he : G.edgeFinset.card + 1 = eFunction n r)
    (hgap : eFunction n (r+1) < eFunction n r + k) (hs : S ⊆ G.neighborFinset z)
    (hk : Admissible K 2) (hw : ∀ ⦃a b⦄, K.Adj a b → a ∈ S ∧ b ∈ S ∧ ¬ G.Adj a b) :
    ∃ D P, WitnessPacking G r D P ∧ (∀ a b, s(a,b) ∈ D → a ∈ S ∧ b ∈ S) ∧
      K.edgeFinset.card ≤ perVertex r k*S.card + perPair r k*D.card := by
  obtain ⟨D,hd,⟨P,hP⟩,hb⟩ := pattern_packing hg hr he hgap hs hk hw
  refine ⟨D,P,hP,?_,?_⟩
  · intro a b hab
    obtain ⟨ha,hb,_⟩ := hw (mem_edgeFinset.mp (hd hab))
    exact ⟨ha,hb⟩
  refine hb.trans (le_of_eq ?_)
  unfold perVertex perPair
  ring

theorem packed_link (hg : Admissible G r) (hr : 2 ≤ r)
    (he : G.edgeFinset.card + 1 = eFunction n r)
    (hgap : eFunction n (r+1) < eFunction n r + k) (hs : S ⊆ G.neighborFinset z)
    (hi : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) (m : ℕ) (hm : 6*m ≤ S.card) :
    ∃ D P, WitnessPacking G r D P ∧ (∀ a b, s(a,b) ∈ D → a ∈ S ∧ b ∈ S) ∧
      3*m*rothNumberNat m ≤ perVertex r k*S.card + perPair r k*D.card := by
  obtain ⟨t,ht,hc⟩ := roth_pattern m
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Parts m) (β := ↥S) (by simp [Parts]; omega)
  let f : Parts m ↪ Fin n := e.trans (Function.Embedding.subtype _)
  have hf (a : Parts m) : f a ∈ S := (e a).property
  let K := (graph t).map f
  have hk : Admissible K 2 := linear_pages (ht.map f)
  have hw : ∀ ⦃a b⦄, K.Adj a b → a ∈ S ∧ b ∈ S ∧ ¬ G.Adj a b := by
    intro a b hab
    obtain ⟨u,v,_,rfl,rfl⟩ := (map_adj ..).mp hab
    exact ⟨hf u,hf v,hi _ (hf u) _ (hf v)⟩
  obtain ⟨D,P,hP,hd,hb⟩ := pack_inside hg hr he hgap hs hk hw
  refine ⟨D,P,hP,hd,?_⟩
  have hK : 3*m*rothNumberNat m = K.edgeFinset.card := by
    change 3*m*rothNumberNat m = ((graph t).map f).edgeFinset.card
    rw [card_edgeFinset_map,hc]
  rw [hK]
  convert! hb using 2; congr 1; exact Subsingleton.elim _ _

theorem large_packing (r k : ℕ) (hr : 2 ≤ r) (h C : ℕ) :
    ∃ M : ℕ, ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {z : Fin n} {S : Finset (Fin n)},
    Admissible G r → G.edgeFinset.card + 1 = eFunction n r →
    eFunction n (r+1) < eFunction n r + k → S ⊆ G.neighborFinset z →
    (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) → M ≤ S.card →
    ∃ D P, WitnessPacking G r D P ∧ (∀ a b, s(a,b) ∈ D → a ∈ S ∧ b ∈ S) ∧
      C*S.card^(2*h) < S.card*D.card^h := by
  let A := perVertex r k
  let B := perPair r k
  have hB : 0 < B := by unfold B perPair; omega
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((large_roth 1
    (show (0:ℝ) < ((12*A+1 : ℕ) : ℝ) by positivity)).and
    (large_roth h (show (0:ℝ) < ((C+1 : ℕ) : ℝ)*12^(2*h)*(B:ℝ)^h by positivity)))
  refine ⟨6*(N+1),?_⟩
  intro n G z S hg he hgap hs hi hc
  let m := S.card / 6
  have h₁ : S.card ≤ 12*m := by unfold m; omega
  have h₂ : m ≤ S.card := by unfold m; omega
  obtain ⟨D,P,hP,hd,hb⟩ := packed_link hg hr he hgap hs hi m (by unfold m; omega)
  refine ⟨D,P,hP,hd,?_⟩
  obtain ⟨ha,ha'⟩ := hN m (by unfold m; omega)
  rw [pow_one] at ha
  have hu : (12*A+1)*m^2 < m*(m*rothNumberNat m) := by exact_mod_cast ha
  have hu' : A*S.card ≤ m*rothNumberNat m := by
    have hu'' : m*(A*(12*m)) < m*(m*rothNumberNat m) := by
      exact lt_of_le_of_lt (by nlinarith) hu
    exact (Nat.mul_le_mul_left A h₁).trans (Nat.lt_of_mul_lt_mul_left hu'').le
  have hl : m*rothNumberNat m ≤ B*D.card := by
    change 3*m*rothNumberNat m ≤ A*S.card + B*D.card at hb
    rw [mul_assoc] at hb
    omega
  have ha'' : (C+1)*12^(2*h)*B^h*m^(2*h) < m*(m*rothNumberNat m)^h := by exact_mod_cast ha'
  apply Nat.lt_of_mul_lt_mul_left (a := B^h)
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le ha'' ?_)
  · calc
      _ ≤ B^h*((C+1)*(12*m)^(2*h)) := by gcongr; omega
      _ = _ := by ring
  calc
    _ ≤ S.card*(B*D.card)^h := by gcongr
    _ = _ := by rw [mul_pow]; ring

end Erdos600.Structural

/-! ## Clearing a pattern supported on an arbitrary independent set -/

open Finset SimpleGraph
open scoped Classical

namespace Erdos600.Structural

variable {n r k : ℕ} {G H K : SimpleGraph (Fin n)} {a b x y : Fin n} {S : Finset (Fin n)}

theorem above_max (hg : Admissible G r) (K : SimpleGraph (Fin n)) :
    ∃ H, G ≤ H ∧ H ≤ G ⊔ K ∧ Admissible H (r+1) ∧
      ∀ L, G ≤ L → L ≤ G ⊔ K → Admissible L (r+1) → L.edgeFinset.card ≤ H.edgeFinset.card := by
  let A := univ.filter (fun L : SimpleGraph (Fin n) => G ≤ L ∧ L ≤ G ⊔ K ∧ Admissible L (r+1))
  have hg' : Admissible G (r+1) := fun _ _ h => ⟨(hg h).1,(hg h).2.trans (Nat.lt_succ_self _)⟩
  obtain ⟨H,hh,hm⟩ := exists_max_image A (fun L => L.edgeFinset.card)
    (show A.Nonempty from ⟨G,mem_filter.mpr ⟨mem_univ _,le_rfl,le_sup_left,hg'⟩⟩)
  obtain ⟨ha,hb,hc⟩ := (mem_filter.mp hh).2
  exact ⟨H,ha,hb,hc,fun L h₁ h₂ h₃ => hm L (mem_filter.mpr ⟨mem_univ _,h₁,h₂,h₃⟩)⟩

theorem untouched (hle : G ≤ H) (h : H.Adj x y)
    (hn : s(x,y) ∉ (removed H G).biUnion (footprint H)) :
    G.Adj x y ∧ pages H x y = pages G x y := by
  have he : G.Adj x y := by
    by_contra ht
    exact hn (mem_biUnion.mpr ⟨_,mem_removed.mpr ⟨h,ht⟩,mem_insert_self ..⟩)
  refine ⟨he,Subset.antisymm ?_ (pages_mono hle)⟩
  intro t ht
  obtain ⟨ha,hb⟩ := mem_pages.mp ht
  apply mem_pages.mpr
  constructor
  · by_contra hf
    exact hn (mem_biUnion.mpr ⟨_,mem_removed.mpr ⟨ha,hf⟩,footprint_member h hb.symm⟩)
  by_contra hf
  rw [Sym2.eq_swap] at hn
  exact hn (mem_biUnion.mpr ⟨_,mem_removed.mpr ⟨hb,hf⟩,footprint_member h.symm ha.symm⟩)

theorem chord_if_free (hh : Admissible H (r+1)) (h : Light H r a b)
    (hf : ∀ t ∈ pages H a b, (pages H a t).card < r ∧ (pages H b t).card < r) :
    Admissible (H ⊔ edge a b) (r+1) := by
  intro x y he
  rcases (sup_adj _ _ _ _).mp he with e | e
  · refine ⟨(hh e).1.mono (pages_mono le_sup_left), ?_⟩
    by_cases hn : pages (H ⊔ edge a b) x y ⊆ pages H x y
    · exact lt_of_le_of_lt (card_le_card hn) (hh e).2
    obtain ⟨z,hz,hm⟩ := not_subset.mp hn
    have hu := extra_page e (mem_sdiff.mpr ⟨hz,hm⟩)
    have hv := extra_page e.symm (mem_sdiff.mpr ⟨by rw [pages_swap]; exact hz,
      by rw [pages_swap]; exact hm⟩)
    apply lt_of_le_of_lt (add_page_bound e h.2.1)
    apply Nat.succ_lt_succ
    have hx : x ∈ pages H a b → (pages H x a).card < r ∧ (pages H x b).card < r := by
      intro hx
      rw [pages_swap H x a,pages_swap H x b]
      exact hf x hx
    have hy := hf y
    have := e.ne
    grind
  rcases (edge_adj _ _ _ _).mp e with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩
  · rw [spine_pages]
    exact ⟨h.2.2.1,Nat.lt_succ_of_le h.2.2.2⟩
  rw [pages_swap,spine_pages]
  exact ⟨h.2.2.1,Nat.lt_succ_of_le h.2.2.2⟩

theorem avoid_insert (hle : G ≤ H) (hu : H ≤ G ⊔ K)
    (hk : K.Adj a b)
    (hi : ∀ ⦃x y⦄, K.Adj x y → x ∈ S ∧ y ∈ S) (hs : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (hn : s(a,b) ∉ (removed H G).biUnion (footprint K)) :
    ¬ H.Adj a b ∧ pages H a b = pages G a b := by
  have ha := hi hk
  have hd : ¬ H.Adj a b := by
    intro he
    exact hn (mem_biUnion.mpr ⟨_,mem_removed.mpr ⟨he,hs _ ha.1 _ ha.2⟩,mem_insert_self ..⟩)
  refine ⟨hd,Subset.antisymm ?_ (pages_mono hle)⟩
  intro t ht
  obtain ⟨hx,hy⟩ := mem_pages.mp ht
  by_cases h : t ∈ S
  · have h₁ : ¬ G.Adj a t := hs _ ha.1 _ h
    have h₂ : ¬ G.Adj b t := hs _ ha.2 _ h
    have h₃ : K.Adj b t := Or.resolve_left (hu hy) h₂
    exact (hn (mem_biUnion.mpr ⟨_,mem_removed.mpr ⟨hx,h₁⟩,footprint_member hk h₃.symm⟩)).elim
  exact mem_pages.mpr ⟨Or.resolve_right (hu hx) (fun u => h (hi u).2),
    Or.resolve_right (hu hy) (fun u => h (hi u).2)⟩


def trimCost (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => 15 + trimCost r i * (1+(2*(r+1)+1)*(2*r-1))

theorem trim_pattern (r : ℕ) (hr : 2 ≤ r) (i : ℕ) (hir : i ≤ r)
    (hg : Admissible G r) (hk : Admissible K 2)
    (hi : ∀ ⦃x y⦄, K.Adj x y → x ∈ S ∧ y ∈ S) (hs : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (hp : ∀ ⦃x y⦄, K.Adj x y → (pages G x y).card ≤ i)
    (hgap : eFunction n (r+1) ≤ G.edgeFinset.card+k) :
    K.edgeFinset.card ≤ trimCost r i * k := by
  induction i generalizing G K k with
  | zero =>
    have hu : SeparateEdges G K := by
      intro a b h
      exact ⟨hs _ (hi h).1 _ (hi h).2,card_eq_zero.mp (Nat.eq_zero_of_le_zero (hp h))⟩
    have hv : SeparateEdges K G := by
      intro a b h
      refine ⟨fun h' => (hu h').1 h,eq_empty_iff_forall_notMem.mpr ?_⟩
      intro t ht
      obtain ⟨ha,hb⟩ := mem_pages.mp ht
      exact hs _ (hi ha).1 _ (hi hb).1 h
    have h : G.edgeFinset.card + K.edgeFinset.card < eFunction n (r+1) :=
      (joined_count hg hk hr hu hv).trans_le (threshold_mono (Nat.le_succ r))
    rw [trimCost,one_mul]
    omega
  | succ i ih =>
    obtain ⟨H,hle,hu,hh,hm⟩ := above_max hg K
    let A := removed H G
    have hc : A.card ≤ k := by
      have ht := hh.lt_threshold
      have he : G.edgeFinset ⊆ H.edgeFinset := by
        intro e
        induction e using Sym2.ind with
        | h a b => exact fun he => mem_edgeFinset.mpr (hle (mem_edgeFinset.mp he))
      unfold A removed
      rw [card_sdiff_of_subset he]
      omega
    have hA : A ⊆ K.edgeFinset := by
      intro e
      induction e using Sym2.ind with
      | h a b =>
        intro he
        obtain ⟨h,hn⟩ := mem_removed.mp he
        exact mem_edgeFinset.mpr (Or.resolve_left (hu h) hn)
    let D := A.biUnion (footprint K)
    let F := (A.biUnion (footprint H)) ∩ G.edgeFinset
    have hD : D ⊆ K.edgeFinset := biUnion_subset.mpr fun _ he => footprint_subset (hA he)
    have hD' : D.card ≤ k*5 :=
      (union_bound (m := 5) (fun _ he => footprint_bound hk (hA he))).trans
        (Nat.mul_le_mul_right _ hc)
    have hF : F.card ≤ k*(2*(r+1)+1) := by
      refine (card_le_card inter_subset_left).trans
        ((union_bound (m := 2*(r+1)+1) ?_).trans (Nat.mul_le_mul_right _ hc))
      exact fun _ he => footprint_bound hh (mem_sdiff.mp he).1
    let G' := repaired G F
    let K' := repaired K D
    have hg' : Admissible G' r := supported_admissible hg (deleteEdges_le _)
    have hk' : Admissible K' 2 := supported_admissible hk (deleteEdges_le _)
    have hp' : ∀ ⦃a b⦄, K'.Adj a b → (pages G' a b).card ≤ i := by
      intro a b h
      have h₀ := repaired_le K D h
      obtain ⟨hn,heq⟩ := avoid_insert hle hu h₀ hi hs (deleteEdges_adj.mp h.1).2
      have ha := hp h₀
      have hsub : pages G' a b ⊆ pages G a b := pages_mono (repaired_le ..)
      by_contra! hbig
      have hsame := eq_of_subset_of_card_le hsub (by omega)
      have hl : Light H r a b := by
        rw [Light,heq,← hsame]
        exact ⟨h.ne,hn,card_pos.mp (by omega),(card_le_card hsub).trans (ha.trans hir)⟩
      have hf (x t : Fin n) (ht : G'.Adj x t) : (pages H x t).card < r := by
        have hx := repaired_le G F ht
        have hx' : s(x,t) ∉ A.biUnion (footprint H) := fun h =>
          (deleteEdges_adj.mp ht.1).2 (mem_inter.mpr ⟨h,mem_edgeFinset.mpr hx⟩)
        rw [(untouched hle (hle hx) hx').2]
        exact (hg hx).2
      have hc' : Admissible (H ⊔ edge a b) (r+1) := by
        apply chord_if_free hh hl
        intro t ht
        rw [heq,← hsame] at ht
        exact ⟨hf _ _ (mem_pages.mp ht).1,hf _ _ (mem_pages.mp ht).2⟩
      have hed : edge a b ≤ K := by
        intro u v huv
        rcases (edge_adj _ _ _ _).mp huv with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩
        · exact h₀
        exact h₀.symm
      have hm' := hm _ (hle.trans le_sup_left) (sup_le hu (hed.trans le_sup_right)) hc'
      have hbad : (H ⊔ edge a b).edgeFinset.card ≤ H.edgeFinset.card := by
        convert! hm' using 2; congr 1; exact Subsingleton.elim _ _
      rw [edge_step hn h.ne] at hbad
      omega
    let c := 1+(2*(r+1)+1)*(2*r-1)
    have hg0 : eFunction n (r+1) ≤ G'.edgeFinset.card+c*k := by
      have h₁ := exact_repair_cost hg F inter_subset_right
      have h₂ := Nat.mul_le_mul_right (2*r-1) hF
      have h₃ : c*k = k+k*(2*(r+1)+1)*(2*r-1) := by unfold c; ring
      rw [h₃]
      unfold G'
      omega
    have h₄ := ih (by omega) hg' hk' (fun _ _ h => hi (repaired_le K D h))
      (fun a ha b hb h => hs _ ha _ hb (repaired_le G F h)) hp' hg0
    have h₅ : K.edgeFinset.card ≤ K'.edgeFinset.card + D.card*3 := exact_repair_cost hk D hD
    rw [trimCost]
    unfold c at h₄
    rw [add_mul,mul_assoc]
    omega

end Erdos600.Structural

open Finset SimpleGraph
open scoped Classical

namespace Erdos600.Structural

variable {n r k : ℕ} {G K : SimpleGraph (Fin n)} {S : Finset (Fin n)}

/-- Both endpoints of each chosen pair reserve the same r+1 neighbors. -/
inductive SharedPacking (G : SimpleGraph (Fin n)) (r : ℕ) :
    Finset (Sym2 (Fin n)) → (Fin n → Finset (Fin n)) → Prop
  | empty : SharedPacking G r ∅ (fun _ => ∅)
  | add {D P a b U} : SharedPacking G r D P → a ≠ b → ¬ G.Adj a b → s(a,b) ∉ D →
      U ⊆ pages G a b \ P a → U.card = r+1 → U ⊆ pages G b a \ P b →
      SharedPacking G r (insert s(a,b) D) (growRow (growRow P a U) b U)

theorem SharedPacking.lists {D P} (h : SharedPacking G r D P) : WitnessPacking G r D P := by
  induction h with
  | empty => exact .empty
  | @add D P a b U h hn he hd hu hc hv ih =>
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < U.card by omega)
    exact ih.add hn he hd hu hc hv hc ⟨t,ht,ht⟩

theorem shared_packing (hg : Admissible G r) (hr : 2 ≤ r)
    (hgap : eFunction n (r+1) ≤ G.edgeFinset.card+k)
    (hk : Admissible K 2) (hi : ∀ ⦃a b⦄, K.Adj a b → a ∈ S ∧ b ∈ S)
    (hs : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) :
    ∃ D ⊆ K.edgeFinset, (∃ P, SharedPacking G r D P) ∧ K.edgeFinset.card ≤
      trimCost r r*(k+D.card*(2*(r+1))*(2*r-1)) + D.card*3 := by
  let A := K.edgeFinset.powerset.filter fun D => ∃ P, SharedPacking G r D P
  obtain ⟨D,hD,hm⟩ := exists_max_image A Finset.card (show A.Nonempty from
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),_,SharedPacking.empty⟩⟩)
  obtain ⟨hd,P,hP⟩ := mem_filter.mp hD
  have hd' := mem_powerset.mp hd
  refine ⟨D,hd',⟨P,hP⟩,?_⟩
  let F := S.biUnion fun a => cut a (P a ∩ G.neighborFinset a)
  have hF : F ⊆ G.edgeFinset := biUnion_subset.mpr fun _ _ => cut_subset inter_subset_right
  have hc : F.card ≤ D.card*(2*(r+1)) :=
    (card_biUnion_le ..).trans ((sum_le_sum (fun _ _ =>
      card_image_le.trans (card_le_card inter_subset_left))).trans (hP.lists.cost S))
  let H := repaired G F
  let L := repaired K D
  have hh : Admissible H r := supported_admissible hg (deleteEdges_le _)
  have hl : Admissible L 2 := supported_admissible hk (deleteEdges_le _)
  have h₀ : eFunction n (r+1) ≤ H.edgeFinset.card + (k+D.card*(2*(r+1))*(2*r-1)) := by
    have := exact_repair_cost hg F hF
    have := Nat.mul_le_mul_right (2*r-1) hc
    unfold H
    omega
  have hu (a b) (ha : a ∈ S) : pages H a b ⊆ pages G a b \ P a := by
    intro t ht
    have h := pages_mono (repaired_le G F) ht
    exact mem_sdiff.mpr ⟨h,fun hp => (deleteEdges_adj.mp (mem_pages.mp ht).1.1).2
      (mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨t,mem_inter.mpr
        ⟨hp,(G.mem_neighborFinset ..).mpr (mem_pages.mp h).1⟩,rfl⟩⟩)⟩
  have hp : ∀ ⦃a b⦄, L.Adj a b → (pages H a b).card ≤ r := by
    intro a b hab
    have h := repaired_le K D hab
    obtain ⟨ha,hb⟩ := hi h
    by_contra! hbig
    obtain ⟨U,hU,hc⟩ := exists_subset_card_eq (show r+1 ≤ _ from hbig)
    have hV : U ⊆ pages H b a := by rw [pages_swap]; exact hU
    have h' := hm (insert s(a,b) D) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset (mem_edgeFinset.mpr h) hd'),
        _,hP.add h.ne (hs _ ha _ hb) (deleteEdges_adj.mp hab.1).2
          (hU.trans (hu a b ha)) hc (hV.trans (hu b a hb))⟩)
    rw [card_insert_of_notMem (show s(a,b) ∉ D from (deleteEdges_adj.mp hab.1).2)] at h'
    omega
  have hb := trim_pattern r hr r le_rfl hh hl (fun _ _ h => hi (repaired_le K D h))
    (fun a ha b hb h => hs _ ha _ hb (repaired_le G F h)) hp h₀
  have he : K.edgeFinset.card ≤ L.edgeFinset.card + D.card*3 := exact_repair_cost hk D hd'
  omega

end Erdos600.Structural
