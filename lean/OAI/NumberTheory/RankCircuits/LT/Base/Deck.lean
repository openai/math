module
public import OAI.NumberTheory.RankCircuits.LT.Base.Transfer

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

namespace Flight
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable (t : Flight K L)

lemma pow_d : t.σ ^ t.d = 1 := t.order ▸ pow_orderOf_eq_one _

@[simp] lemma σ_i (x : K) : t.σ (t.i x) = t.i x :=
  (t.fixed _).mpr ⟨_,rfl⟩

@[simp] lemma job_i (x : K) : t.job (t.i x) = t.i x := t.σ_i x

def deck (j : ℕ) : L →+* L := (t.σ ^ j).toRingHom

@[simp] lemma deck_zero : t.deck 0 = RingHom.id _ := by unfold deck; rw [pow_zero]; rfl
@[simp] lemma deck_one : t.deck 1 = t.job := by unfold deck; rw [pow_one]
@[simp] lemma deck_d : t.deck t.d = RingHom.id _ := by unfold deck; rw [t.pow_d]; rfl
lemma deck_add (m n : ℕ) : t.deck (m+n) = (t.deck m).comp (t.deck n) := by
  unfold deck; rw [pow_add]; rfl

lemma deck_iterate (j : ℕ) (x : L) : t.deck j x = t.job^[j] x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Nat.add_comm, deck_add,
      deck_one, RingHom.comp_apply, ih]

lemma job_d (x : L) : t.job^[t.d] x = x := by rw [← deck_iterate, deck_d]; rfl

@[simp] lemma deck_i (j : ℕ) (x : K) : t.deck j (t.i x) = t.i x := by
  rw [deck_iterate]
  exact Function.IsFixedPt.iterate (t.job_i x) j

@[simp] lemma comp_deck_comp (b : Emb L) (j : ℕ) :
    (b.comp (t.deck j)).comp t.i = b.comp t.i := Emb.ext fun x => by simp

lemma comp_deck_inj (b : Emb L) :
    Set.InjOn (fun j => b.comp (t.deck j)) (Finset.range t.d) := by
  intro i hi j hj e
  apply pow_injOn_Iio_orderOf (x:=t.σ) (by simpa [t.order] using hi) (by simpa [t.order] using hj)
  exact RingEquiv.ext fun x => b.injective (DFunLike.congr_fun e x)

lemma deck_trace (x : L) : ∃ y, t.i y = ∑ j ∈ Finset.range t.d, t.deck j x := by
  apply (t.fixed _).mp
  have h := Finset.sum_range_succ' (fun j => t.deck j x) t.d
  rw [Finset.sum_range_succ] at h
  simp only [deck_zero, deck_d, add_left_inj] at h
  rw [map_sum, h]
  exact Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm, deck_add, deck_one]; rfl

private lemma set_unique (s t : Finset (Emb L))
    (h : ∀ x, ∑ a ∈ s, a x = ∑ a ∈ t, a x) : s = t := by
  have hli : LinearIndependent QB (fun b : Emb L => (b : L → QB)) :=
    (linearIndependent_monoidHom L QB).comp (fun b : Emb L => b.hom.toMonoidHom)
      (fun _ _ e => Emb.ext fun x => DFunLike.congr_fun e x)
  have he := Fintype.linearIndependent_iff.mp hli
    (fun b => (if b ∈ s then 1 else 0) - if b ∈ t then 1 else 0) (by
      ext x
      simp [sub_mul, Finset.sum_sub_distrib, h])
  ext b
  specialize he b
  split_ifs at he <;> simp_all

lemma comp_trans {b c : Emb L} (e : b.comp t.i = c.comp t.i) :
    ∃ j < t.d, b.comp (t.deck j) = c := by
  let s (a : Emb L) := (Finset.range t.d).image (fun j => a.comp (t.deck j))
  have he : s b = s c := set_unique _ _ (by
    intro x
    simp only [s, Finset.sum_image (t.comp_deck_inj _), Emb.comp_apply, ← map_sum]
    obtain ⟨y,hy⟩ := t.deck_trace x
    rw [← hy]
    exact DFunLike.congr_fun e y)
  have : c ∈ s b := by
    rw [he]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr t.prime.pos, by rw [deck_zero]; rfl⟩
  simpa [s] using this

lemma lifts_eq (b : Emb L) :
    lifts t.i (b.comp t.i) = (Finset.range t.d).image (fun j => b.comp (t.deck j)) := by
  ext c
  simp only [mem_lifts, Finset.mem_image, Finset.mem_range]
  exact ⟨fun h => t.comp_trans h.symm, by rintro ⟨_,_,rfl⟩; exact comp_deck_comp ..⟩

lemma card_lifts (a : Emb K) : (lifts t.i a).card = t.d := by
  obtain ⟨b,rfl⟩ := a.extend t.i
  rw [lifts_eq, Finset.card_image_iff.mpr (t.comp_deck_inj b), Finset.card_range]

lemma finrank : Module.finrank ℚ L = Module.finrank ℚ K * t.d := by
  have : ∑ a : Emb K, (lifts t.i a).card = Fintype.card (Emb L) := by
    have hs (a : Emb K) : lifts t.i a = Finset.univ.filter (fun b => b.comp t.i = a) := by
      ext; simp
    simp_rw [hs, Finset.card_filter]
    rw [Finset.sum_comm]; simp
  simpa [card_lifts, Emb.card] using this.symm

lemma i_N (x : L) : t.i (t.N x) = ∏ j ∈ Finset.range t.d, t.job^[j] x := by
  let b : Emb L := Classical.arbitrary _
  apply b.injective
  change b.comp t.i (normMap t.i x) = _
  rw [normMap_emb, t.lifts_eq, Finset.prod_image (t.comp_deck_inj b)]
  simp [deck_iterate]

lemma N_i (x : K) : t.N (t.i x) = x ^ t.d := by
  apply t.i.injective
  rw [i_N]
  simp_rw [← deck_iterate]; simp

lemma N_job (x : L) : t.N (t.job x) = t.N x := by
  apply t.i.injective
  calc
    _ = t.job (t.i (t.N x)) := by
      rw [i_N, i_N, map_prod]
      simp_rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    _ = _ := t.job_i _
