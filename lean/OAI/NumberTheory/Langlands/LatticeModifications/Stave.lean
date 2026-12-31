module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxCouplet
public import OAI.NumberTheory.Langlands.LatticeModifications.Drum
public import OAI.CategoryTheory.Langlands.ReductionTail

/-!
# Raw chord estimate with an arbitrary fixed drum tape
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open Filter _root_.Topology
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}
  {r : Station I l y} {A : Badges} {i : I}
  {d : Drum S I} {t : d.Tape A} {ε δ H : ℝ}

structure Drum.Stave (d : Drum S I) (t : d.Tape A) (r : Station I l y) (i : I)
    (δ ε : ℝ) : Prop where
  lyric : r.Lyric A i δ (ε/2)
  small : t.length * (3/(d.micro r i).lg^2) ≤ ε/2

lemma Drum.stave (hd : d.Good r U t) (hv : r.Valid U A) (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ i in U.f, d.Stave t r i δ ε := by
  obtain ⟨δ,hδ,h⟩ := hv.lyric (half_pos he)
  refine ⟨δ,hδ,?_⟩
  by_cases ht : t = []
  · subst t
    filter_upwards [h] with i hi
    exact ⟨hi, by simpa using (half_pos he).le⟩
  have hm := hv.flight.big _ (Badges.mem_atSlot.mp (hd ht).fast.1).1
  have hpow : Tendsto (fun i => (d.micro r i).lg^2) U.f atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hm.lg
  have hlim : Tendsto (fun i => t.length * (3/(d.micro r i).lg^2)) U.f (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (3:ℝ))).div_atTop hpow).const_mul (t.length : ℝ)
  filter_upwards [h,hlim.eventually (ge_mem_nhds (half_pos he))] with i hi hi'
  exact ⟨hi,hi'⟩

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

def Drum.Echo (d : Drum S I) (t : d.Tape A) (r : Station I l y) (i : I)
    (D : Vox R p C) (X Y : r.poses A i) (H : ℝ) :=
  t ≠ [] → ∀ n : d.Note A,
    D.InChord (d.chip r) (d.note r i X n) (d.note r i Y n) H 0 0

variable [VelocityKit.{0}] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]

lemma Drum.Stave.dyad (h : d.Stave t r i δ ε)
    (q : Vocalist R p C)
    (hr : q.vox.RankLaw) (hc : q.vox.ContactLaw)
    (hH : 0 < H) {X Y : r.poses A i} {g}
    (hf : r.FairChord A i q.vox X Y H g δ)
    (hx : d.Echo t r i q.vox X Y H)
    (P : Reserve) :
    Dyad H (d.cut r q.vox P A t i X) (d.cut (r.tip g) q.vox P A t i Y)
      (d.stretch r i (P.mass A (r.micro i) * (r.s i).weight A) t.length)
      (ε*H) := by
  rw [← r.quota_eq]
  let e := 3/(d.micro r i).lg^2
  have he : t.length * e + ε/2 ≤ ε := by
    have : t.length * e ≤ ε/2 := h.small
    linarith
  apply Dyad.weaken _ (mul_le_mul_of_nonneg_right he hH.le)
  have hy := h.lyric.dyad q hr hc hH hf P
  clear he h
  induction t with
  | nil => simp only [List.length_nil,Nat.cast_zero,zero_mul,zero_add]; exact hy
  | cons n t ih =>
    have hx := hx (by simp)
    rw [List.length_cons, Nat.cast_add, Nat.cast_one,
      show ((t.length + 1) * e + ε / 2) * H = e * H + (t.length * e + ε/2)*H by ring]
    refine Dyad.mul q hr ?_ (ih (fun _ => hx))
    have hh := (hx n).dyad hr hc hH le_rfl (s := 0) (t := 0)
      (sq_nonneg _) (sub_self _)
    rw [neg_zero,Real.exp_zero,mul_one,zero_add] at hh
    exact hh

omit [VelocityKit] [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] in
lemma Dyad.endgame {X : FB C} {x y : Sb (gen C X)} {u h m W : ℝ}
    (hh : 0 < h) (hW : u*h ≤ W) (hy : Dyad (u*h) x y m (ε/h * (u*h))) :
    gap (genTail W (u*h) x) (genTail W (u*h) y) ≤ ε * (u*m) := by
  rw [genTail_of_le hW, genTail_of_le hW]
  refine ((Mor.gap_push ..).trans hy.bill).trans_eq ?_
  field_simp

end OAI.NumberTheory.Langlands.LatticeModifications
