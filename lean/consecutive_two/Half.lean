import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

open Finset

namespace TrianglePacking

variable {V : Type*} [DecidableEq V] (N : V → Finset V)

def Valid (S : Finset V) : Prop :=
  (∀ v ∈ S, ∀ w ∈ N v, w ∉ S) ∧ ∀ v, (N v ∩ S).card ≤ 2

def cost (v : V) : ℕ := 6 - (N v).card

def send (S : Finset V) (w : V) : ℕ :=
  if w ∈ S then cost N w
  else if (N w ∩ S).card = 2 then (∑ i ∈ N w ∩ S, cost N i) - 3
  else 0

variable {N} {S : Finset V}

omit [DecidableEq V] in
private theorem lower (deg : ∀ v, (N v).card ≤ 3) (T : Finset V) :
    T.card * 3 ≤ ∑ i ∈ T, cost N i := by
  simpa using card_nsmul_le_sum T (cost N) 3 (fun i _ => by
    unfold cost
    have := deg i
    omega)

private theorem active (deg : ∀ v, (N v).card ≤ 3) {w : V}
    (h : w ∈ S ∨ (N w ∩ S).card = 2) :
    ∃ i ∈ S, (w ∈ S → i = w) ∧ (w ∉ S → i ∈ N w) ∧
      3 ≤ cost N i ∧ cost N i ≤ send N S w := by
  by_cases hw : w ∈ S
  · exact ⟨w, hw, fun _ => rfl, fun hn => False.elim (hn hw),
      by unfold cost; have := deg w; omega, by simp [send, hw]⟩
  have hc := h.resolve_left hw
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (N w ∩ S).card by omega)
  obtain ⟨hin, his⟩ := mem_inter.mp hi
  refine ⟨i, his, fun hh => False.elim (hw hh), fun _ => hin,
    by unfold cost; have := deg i; omega, ?_⟩
  have hl := lower deg ((N w ∩ S).erase i)
  rw [card_erase_of_mem hi, hc] at hl
  have ht := sum_erase_add (N w ∩ S) (cost N) hi
  simp [send, hw, hc]
  omega

private theorem extend (symm : ∀ x y, x ∈ N y ↔ y ∈ N x) (loop : ∀ v, v ∉ N v)
    {T : Finset V} {v : V} (hs : Valid N S) (sub : T ⊆ S)
    (ready : ∀ w ∈ N v, w ∉ T ∧ (N w ∩ T).card ≤ 1) :
    Valid N (insert v T) := by
  constructor
  · intro x hx y hy
    rcases mem_insert.mp hx with rfl | hxT
    · exact fun h => (mem_insert.mp h).elim
        (fun e => loop _ (e ▸ hy)) (ready y hy).1
    · intro h
      rcases mem_insert.mp h with rfl | h
      · exact (ready x ((symm _ _).mp hy)).1 hxT
      · exact hs.1 x (sub hxT) y hy (sub h)
  · intro w
    by_cases hw : v ∈ N w
    · rw [inter_insert_of_mem hw]
      have h := (ready w ((symm _ _).mp hw)).2
      have := card_insert_le v (N w ∩ T)
      omega
    · rw [inter_insert_of_notMem hw]
      exact (card_le_card (inter_subset_inter (Subset.refl _) sub)).trans (hs.2 w)

private theorem covered (symm : ∀ x y, x ∈ N y ↔ y ∈ N x) (loop : ∀ v, v ∉ N v)
    (deg : ∀ v, (N v).card ≤ 3) (hs : Valid N S)
    (opt : ∀ T, Valid N T → ∑ i ∈ T, cost N i ≤ ∑ i ∈ S, cost N i)
    {v : V} (hv : v ∉ S) : cost N v ≤ ∑ w ∈ N v, send N S w := by
  by_contra! h
  have lim : cost N v ≤ 6 := Nat.sub_le _ _
  have small : ∀ w ∈ N v, send N S w < 3 → w ∉ S ∧ (N w ∩ S).card ≤ 1 := by
    intro w _ hw
    have hna : ¬ (w ∈ S ∨ (N w ∩ S).card = 2) := by
      intro ha
      obtain ⟨_, _, _, _, h1, h2⟩ := active deg ha
      omega
    have hc : (N w ∩ S).card ≠ 2 := fun he => hna (.inr he)
    exact ⟨fun hm => hna (.inl hm), by have := hs.2 w; omega⟩
  by_cases act : ∃ w ∈ N v, w ∈ S ∨ (N w ∩ S).card = 2
  · obtain ⟨w, hw, ha⟩ := act
    obtain ⟨i, hi, he, hn, h3, hsend⟩ := active deg ha
    have ht := sum_erase_add (N v) (send N S) hw
    have sub := erase_subset i S
    have ready : ∀ z ∈ N v, z ∉ S.erase i ∧ (N z ∩ S.erase i).card ≤ 1 := by
      intro z hz
      rw [inter_erase]
      by_cases ez : z = w
      · subst z
        constructor
        · intro hm
          exact (mem_erase.mp hm).1 (he (mem_erase.mp hm).2).symm
        · by_cases hwS : w ∈ S
          · have hc : N w ∩ S = ∅ := by
              apply eq_empty_iff_forall_notMem.mpr
              intro y hy
              exact hs.1 w hwS y (mem_inter.mp hy).1 (mem_inter.mp hy).2
            simp [hc]
          · rw [card_erase_of_mem (mem_inter.mpr ⟨hn hwS, hi⟩)]
            have := hs.2 w
            omega
      · have hb := single_le_sum (f := send N S) (fun _ _ => Nat.zero_le _)
            (mem_erase.mpr ⟨ez, hz⟩)
        obtain ⟨hzS, hc⟩ := small z hz (by omega)
        exact ⟨fun hmem => hzS (sub hmem), (card_le_card (erase_subset _ _)).trans hc⟩
    have ho := opt _ (extend symm loop hs sub ready)
    rw [sum_insert (show v ∉ S.erase i from fun hmem => hv (sub hmem))] at ho
    have := sum_erase_add S (cost N) hi
    omega
  · have ready : ∀ w ∈ N v, w ∉ S ∧ (N w ∩ S).card ≤ 1 := by
      intro w hw
      have ha : w ∉ S := fun hwS => act ⟨w, hw, .inl hwS⟩
      have hb : (N w ∩ S).card ≠ 2 := fun hh => act ⟨w, hw, .inr hh⟩
      exact ⟨ha, by have := hs.2 w; omega⟩
    have ho := opt _ (extend symm loop hs (Subset.refl S) ready)
    rw [sum_insert hv] at ho
    omega


private theorem outside (symm : ∀ x y, x ∈ N y ↔ y ∈ N x) (loop : ∀ v, v ∉ N v)
    (deg : ∀ v, (N v).card ≤ 3) (hs : Valid N S)
    (opt : ∀ T, Valid N T → ∑ i ∈ T, cost N i ≤ ∑ i ∈ S, cost N i)
    {v : V} (hv : v ∉ S) :
    cost N v + (N v \ S).card * send N S v ≤ ∑ w ∈ N v, send N S w := by
  by_cases hc : (N v ∩ S).card = 2
  · have hin : ∑ i ∈ N v ∩ S, cost N i ≤ ∑ i ∈ N v, send N S i := by
      calc
        _ = ∑ i ∈ N v ∩ S, send N S i := sum_congr rfl fun i hi => by
            simp [send, (mem_inter.mp hi).2]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => Nat.zero_le _)
    have hl := lower deg (N v ∩ S)
    have ht := card_sdiff_add_card_inter (N v) S
    have hd := deg v
    have he : (N v \ S).card = 0 ∨ (N v \ S).card = 1 := by omega
    rw [show send N S v = (∑ i ∈ N v ∩ S, cost N i) - 3 by simp [send, hv, hc]]
    unfold cost at *
    rcases he with he | he <;> rw [he] <;> simp only [Nat.zero_mul, Nat.one_mul] <;> omega
  · have := covered symm loop deg hs opt hv
    simpa [show send N S v = 0 by simp [send, hv, hc]] using this

variable [Fintype V]

private theorem balance (symm : ∀ x y, x ∈ N y ↔ y ∈ N x) (S : Finset V) :
    ∑ v ∈ univ \ S, ∑ w ∈ N v, send N S w =
    ∑ w, (N w \ S).card * send N S w := by
  calc
    _ = ∑ v ∈ univ \ S, ∑ w, if w ∈ N v then send N S w else 0 := by
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter]
      simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [← sum_filter]
      have he : (univ \ S).filter (fun v => w ∈ N v) = N w \ S := by
        ext v
        simp [symm w v, and_comm]
      rw [he, sum_const]
      simp

theorem subcubic (N : V → Finset V) (symm : ∀ x y, x ∈ N y ↔ y ∈ N x)
    (loop : ∀ v, v ∉ N v) (deg : ∀ v, (N v).card ≤ 3) :
    ∃ S : Finset V, Valid N S ∧ ∑ v, (6 - (N v).card) ≤ 12 * S.card := by
  classical
  have h0 : Valid N ∅ := by simp [Valid]
  obtain ⟨S, hmem, hmax⟩ := exists_max_image (univ.powerset.filter (Valid N))
    (fun T => ∑ i ∈ T, cost N i)
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), h0⟩⟩
  have hs := (mem_filter.mp hmem).2
  have opt : ∀ T, Valid N T → ∑ i ∈ T, cost N i ≤ ∑ i ∈ S, cost N i :=
    fun T h => hmax T (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), h⟩)
  refine ⟨S, hs, ?_⟩
  let pay (v : V) := (N v \ S).card * send N S v
  have hu : ∑ v ∈ univ \ S, (cost N v + pay v) ≤
      ∑ v ∈ univ \ S, ∑ w ∈ N v, send N S w :=
    sum_le_sum fun v hv => outside symm loop deg hs opt (mem_sdiff.mp hv).2
  rw [sum_add_distrib, balance symm S] at hu
  have ht : ∑ v ∈ S, (cost N v + pay v) ≤ ∑ _v ∈ S, 12 := by
    refine sum_le_sum fun v hv => ?_
    have he : N v \ S = N v := by
      ext w
      exact ⟨fun h => (mem_sdiff.mp h).1, fun h => mem_sdiff.mpr ⟨h,hs.1 v hv w h⟩⟩
    have hd := deg v
    simp [pay, send, hv, he, cost]
    have hc : (N v).card = 0 ∨ (N v).card = 1 ∨ (N v).card = 2 ∨ (N v).card = 3 := by omega
    rcases hc with h | h | h | h <;> simp [h]
  rw [sum_add_distrib, sum_const] at ht
  simp [Nat.mul_comm S.card] at ht
  change ∑ v, cost N v ≤ 12 * S.card
  change ∑ v ∈ univ \ S, cost N v + ∑ v ∈ univ \ S, pay v ≤ ∑ v, pay v at hu
  have h1 := sum_sdiff (f := cost N) (subset_univ S)
  have h2 := sum_sdiff (f := pay) (subset_univ S)
  omega


/-- Regard original edges as elements of E and original triangles as indices in V.
A retained triangle must have all its edges in U. -/
theorem half_extraction {E : Type*} [DecidableEq E] (allEdges : Finset E)
    (T : V → Finset E) (included : ∀ v, T v ⊆ allEdges) (three : ∀ v, (T v).card = 3)
    (linear : ∀ v w, v ≠ w → (T v ∩ T w).card ≤ 1)
    (pages : ∀ e ∈ allEdges, (univ.filter fun v => e ∈ T v).card = 1 ∨
      (univ.filter fun v => e ∈ T v).card = 2) :
    ∃ U : Finset E, U ⊆ allEdges ∧ allEdges.card ≤ 2 * U.card ∧
      ∀ e ∈ U, ∃! v, e ∈ T v ∧ T v ⊆ U := by
  let W (e : E) := univ.filter fun v => e ∈ T v
  let N (v : V) := (T v).biUnion fun e => (W e).erase v
  have adj (x y : V) : x ∈ N y ↔ x ≠ y ∧ ∃ e ∈ T y, e ∈ T x := by
    simp [N, W, and_comm, and_assoc, exists_and_left]
  have symm : ∀ x y, x ∈ N y ↔ y ∈ N x := by
    intro x y
    rw [adj, adj, ne_comm]
    simp only [and_comm]
  have loop : ∀ v, v ∉ N v := by simp [adj]
  have mem (e : E) (v : V) (h : e ∈ T v) : v ∈ W e := by simp [W, h]
  have deg : ∀ v, (N v).card ≤ 3 := by
    intro v
    have h := card_biUnion_le_card_mul (T v) (fun e => (W e).erase v) 1
      (fun e he => by
        rw [card_erase_of_mem (mem e v he)]
        have hp : (W e).card = 1 ∨ (W e).card = 2 := pages e (included v he)
        omega)
    simpa [three] using h
  let f (e : E) := 3 - (W e).card
  have localBound (v : V) : ∑ e ∈ T v, f e ≤ 6 - (N v).card := by
    have he : (∑ e ∈ T v, (f e + ((W e).erase v).card)) = ∑ _e ∈ T v, 2 := by
      refine sum_congr rfl fun e he => ?_
      rw [card_erase_of_mem (mem e v he)]
      have hp : (W e).card = 1 ∨ (W e).card = 2 := pages e (included v he)
      unfold f
      omega
    rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, three] at he
    have hb : (N v).card ≤ ∑ e ∈ T v, ((W e).erase v).card := card_biUnion_le
    omega
  have count : ∑ v, ∑ e ∈ T v, f e = 2 * allEdges.card := by
    calc
      _ = ∑ v, ∑ e ∈ allEdges, if e ∈ T v then f e else 0 := by
        refine sum_congr rfl fun v _ => ?_
        rw [← sum_filter]
        rw [show allEdges.filter (fun e => e ∈ T v) = T v by
          ext e
          exact mem_filter.trans (and_iff_right_of_imp (fun h => included v h))]
      _ = ∑ _e ∈ allEdges, 2 := by
        rw [sum_comm]
        refine sum_congr rfl fun e hEdge => ?_
        rw [← sum_filter]
        change ∑ _ ∈ W e, f e = 2
        rw [sum_const, Nat.nsmul_eq_mul]
        have hp : (W e).card = 1 ∨ (W e).card = 2 := pages e hEdge
        unfold f
        rcases hp with h|h <;> simp [h]
      _ = _ := by simp [Nat.mul_comm]
  obtain ⟨S, hs, size⟩ := subcubic N symm loop deg
  have hd : (↑S : Set V).PairwiseDisjoint T := by
    intro v hv w hw hne
    refine disjoint_left.mpr fun {e} hev hew => ?_
    exact hs.1 v hv w ((adj w v).mpr ⟨Ne.symm hne, e, hev, hew⟩) hw
  have exactSet (v : V) (h : T v ⊆ S.biUnion T) : v ∈ S := by
    by_contra hv
    have sub : T v ⊆ (N v ∩ S).biUnion fun w => T v ∩ T w := by
      intro e he
      obtain ⟨w, hw, hew⟩ := mem_biUnion.mp (h he)
      have hne : w ≠ v := fun eq => hv (eq ▸ hw)
      exact mem_biUnion.mpr ⟨w, mem_inter.mpr ⟨(adj w v).mpr ⟨hne,e,he,hew⟩, hw⟩,
        mem_inter.mpr ⟨he, hew⟩⟩
    have hc := (card_le_card sub).trans
      (card_biUnion_le_card_mul (N v ∩ S) (fun w => T v ∩ T w) 1
        (fun w hw => linear v w (fun eq => hv (eq.symm ▸ (mem_inter.mp hw).2))))
    rw [three, Nat.mul_one] at hc
    have := hs.2 v
    omega
  refine ⟨S.biUnion T, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨v, _, h⟩ := mem_biUnion.mp he
    exact included v h
  · have hh := (sum_le_sum (s := univ) (fun v _ => localBound v)).trans size
    rw [count] at hh
    rw [card_biUnion hd]
    simp only [three, sum_const, Nat.nsmul_eq_mul]
    omega
  · intro e he
    obtain ⟨v, hv, hev⟩ := mem_biUnion.mp he
    refine ⟨v, ⟨hev, fun x hx => mem_biUnion.mpr ⟨v,hv,hx⟩⟩, ?_⟩
    intro w hw
    by_contra hne
    exact hs.1 v hv w ((adj w v).mpr ⟨hne,e,hev,hw.1⟩) (exactSet w hw.2)

end TrianglePacking
