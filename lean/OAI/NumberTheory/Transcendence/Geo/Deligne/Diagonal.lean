module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Dec

/-!
# The diagonal complex

For fixed w the weight spectral sequence at E₁ has a row complex, in
our notation `diag w`, terms Hⁱ(gr (w-i)) with differential the
connecting homomorphism. There is a natural quasi-isomorphism

    dec.gr w → diag w.

This is how décalage transfers purity.
-/

@[expose] public section
noncomputable section

open CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.Deligne.WObj
open Cx

variable (X : WObj) (w : ℤ)
  {i j k m n : ℤ}

def up' (e : m-1=n) : X.W n ⟶ X.W m :=
  e ▸ X.up m

lemma exact' (e : m-1=n) : ShortExact (X.up' e) (X.π m) := by
  subst n; exact X.exact m

lemma inc_up' (e : m-1=n) (x : (X.W n).E i) :
    (X.inc m).f i ((X.up' e).f i x) = (X.inc n).f i x := by
  subst n; exact X.inc_up m x

@[implicit_reducible]
def diag : Cx where
  E i := (X.gr (w-i)).H i
  d {i j} h := ((X.π (w-j)).H j).comp ((X.exact' (by omega)).δ h)
  d_d h k x := by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      ((X.exact' _).les.right k).apply_apply_eq_zero, map_zero]

lemma rep_exists (x : (X.dec.W w).E i) :
    ∃ u, (X.inc (w-i)).f i u = (X.dec.inc w).f i x :=
  ((X.Dec w).val_mem x).1

/-- Regard an element of the shifted weight level as an
element of the unshifted weight level. -/
def rept (i : ℤ) : (X.dec.W w).E i →+ (X.W (w-i)).E i where
  toFun x := (rep_exists X w x).choose
  map_zero' := X.inj _ _ (by rw [(rep_exists X w _).choose_spec, map_zero, map_zero])
  map_add' x y := X.inj _ _ (by
    rw [(rep_exists X w (x+y)).choose_spec, map_add, map_add,
      (rep_exists X w x).choose_spec, (rep_exists X w y).choose_spec])

lemma inc_rept (x : (X.dec.W w).E i) :
    (X.inc (w-i)).f i (X.rept w i x) = (X.dec.inc w).f i x :=
  (rep_exists X w x).choose_spec

lemma up_rept_d (h : i+1=j) (x : (X.dec.W w).E i) :
    (X.up' (show w-i-1=w-j by omega)).f j (X.rept w j ((X.dec.W w).d h x)) =
      (X.W (w-i)).d h (X.rept w i x) :=
  X.inj _ _ (by rw [inc_up', inc_rept, ← Cx.Hom.comm, ← Cx.Hom.comm, inc_rept]; rfl)

lemma cycle_π_rept (x : (X.dec.W w).E i) :
    (X.gr (w-i)).Cycle ((X.π (w-i)).f i (X.rept w i x)) :=
  (X.mem_Dec_inc _ w rfl _).mp (by rw [inc_rept]; exact (X.Dec w).val_mem x)

def diagSpan (i : ℤ) : (X.dec.W w).E i →+ (X.gr (w-i)).H i where
  toFun x := (X.gr (w-i)).cl ((X.π (w-i)).f i (X.rept w i x))
  map_zero' := by simp only [map_zero, cl_zero]
  map_add' x y := by rw [map_add, map_add, cl_add (cycle_π_rept ..) (cycle_π_rept ..)]

def toDiag : X.dec.W w ⟶ X.diag w where
  f := X.diagSpan w
  comm {i j} h x := by
    let s := X.exact' (show w-i-1=w-j by omega)
    change (X.π (w-j)).H j (s.δ h
      ((X.gr (w-i)).cl ((X.π (w-i)).f i (X.rept w i x)))) = _
    rw [s.δ_cl h (X.up_rept_d w h x),
      Cx.Hom.H_cl _ (s.cycle_of_lift h (X.up_rept_d w h x))]
    rfl

lemma toDiag_f (x : (X.dec.W w).E i) :
    (X.toDiag w).f i x = (X.gr (w-i)).cl ((X.π (w-i)).f i (X.rept w i x)) :=
  rfl

lemma toDiag_zero (x : (X.dec.W w).E i)
    (h : (X.dec.inc w).f i x ∈ X.S (w-i-1) i) :
    (X.toDiag w).f i x = 0 := by
  rw [← X.inc_rept, ← π_eq_zero] at h
  rw [toDiag_f, h, cl_zero]

def diagComparison : X.dec.gr w ⟶ X.diag w :=
  ((X.Dec (w-1)).comap (X.Dec w).ι).desc (X.toDiag w)
    (fun i x h => X.toDiag_zero w x
      (((X.mem_Dec' _ _ (by omega) rfl _).mp h).1))

lemma diagComparison_π (x : (X.dec.W w).E i) :
    (X.diagComparison w).f i ((X.dec.π w).f i x) = (X.toDiag w).f i x :=
  rfl

lemma surj_diagComparison (i : ℤ) : Surjective ((X.diagComparison w).f i) := by
  intro y
  obtain ⟨b,hb,rfl⟩ := (X.gr (w-i)).cl_surj y
  obtain ⟨u,rfl⟩ := (X.exact (w-i)).surj i b
  let x := (X.Dec w).sub _ ((X.mem_Dec_inc _ w rfl u).mpr hb)
  have hx : X.rept w i x = u :=
    X.inj _ _ (X.inc_rept w x)
  exact ⟨(X.dec.π w).f i x, by rw [diagComparison_π, toDiag_f, hx]⟩

private lemma exact_ker_aux (h : i+1=j) (x : (X.dec.W w).E j)
    (hx : (X.toDiag w).f j x = 0)
    (hc : (X.dec.gr w).Cycle ((X.dec.π w).f j x)) :
    ∃ y, (X.toDiag w).f i y = 0 ∧
      (X.dec.gr w).d h ((X.dec.π w).f i y) = (X.dec.π w).f j x := by
  rw [toDiag_f, cl_eq_zero (X.cycle_π_rept w x), bdry_iff h] at hx
  obtain ⟨t,ht⟩ := hx
  obtain ⟨b,rfl⟩ := (X.exact (w-j)).surj i t
  rw [(X.π _).comm, ← sub_eq_zero, ← map_sub, π_eq_zero] at ht
  have hb := X.mem_S_inc (w-j) b
  let y : (X.dec.W w).E i := (X.Dec w).sub ((X.inc (w-j)).f i b) (by
    rw [X.mem_Dec' (w-i) w rfl h, show w-i-1=w-j by omega]
    exact ⟨X.mono_S (by omega) i hb, (X.S _).d_mem h hb⟩)
  refine ⟨y, X.toDiag_zero w _ (by rw [show w-i-1=w-j by omega]; exact hb), ?_⟩
  rw [Cx.Cycle, (X.dec.π w).comm, X.dec.π_eq_zero, X.mem_dec_S] at hc
  rw [(X.dec.π w).comm, ← sub_eq_zero, ← map_sub, X.dec.π_eq_zero, X.mem_dec_S]

  constructor
  · rw [map_sub, X.inc_rept, ← Cx.Hom.comm] at ht
    rw [map_sub, ← Cx.Hom.comm, show w-1-j=w-j-1 by omega]
    exact ht
  · change X.dec.tot.d rfl _ ∈ _
    rw [Cx.Hom.comm, map_sub, d_d, zero_sub, map_neg]
    exact AddSubgroup.neg_mem _ hc.1

lemma qiso_diagComparison : (X.diagComparison w).Qiso := by
  refine ((X.diagComparison w).shortExact_ker
    (X.surj_diagComparison w)).qiso_g_iff.mpr (fun j => Cx.exact_iff.mpr ?_)
  let K := (X.diagComparison w).ker
  intro a ha
  obtain ⟨x,hx⟩ := (X.dec.exact w).surj j (K.val a)
  have hz : (X.toDiag w).f j x = 0 := by
    rw [← diagComparison_π, hx]
    exact K.val_mem a
  obtain ⟨y,hy,e⟩ := exact_ker_aux X w (sub_add_cancel j 1) x hz
    (hx.symm ▸ (K.cycle_iff a).mp ha)
  rw [← diagComparison_π] at hy
  exact ⟨K.sub _ hy, K.val_ext (e.trans hx)⟩

namespace Hom
variable {X} {Y : WObj}

lemma up'_comm (f : X ⟶ Y) (e : m-1=n) :
    X.up' e ≫ f.W m = f.W n ≫ Y.up' e := by
  subst n; exact f.up_comm m

lemma Hπ_comm (f : X ⟶ Y) (m : ℤ) (x) :
    (Y.π m).H i ((f.W m).H i x) = (f.gr m).H i ((X.π m).H i x) := by
  rw [← AddMonoidHom.comp_apply, ← Cx.comp_H, ← f.π_comm, Cx.comp_H]
  rfl

def diag (f : X ⟶ Y) : X.diag w ⟶ Y.diag w where
  f i := (f.gr (w-i)).H i
  comm {i j} h x :=
    let e : w-i-1=w-j := by omega
    let k := (X.exact' e).naturality (Y.exact' e) (f.W (w-j)) (f.W (w-i)) (f.gr (w-i))
      (f.up'_comm e).symm (f.π_comm _).symm h x
    (congrArg ((Y.π (w-j)).H j) k).trans (f.Hπ_comm _ _)

lemma rept_comm (f : X ⟶ Y) (x : (X.dec.W w).E i) :
    (f.W (w-i)).f i (X.rept w i x) = Y.rept w i ((f.dec.W w).f i x) := by
  apply Y.inj (w-i)
  rw [← f.inc_comm_apply, inc_rept, inc_rept]
  rfl

lemma diagSpan_comm (f : X ⟶ Y) (x : (X.dec.W w).E i) :
    (f.gr (w-i)).H i ((X.toDiag w).f i x) =
      (Y.toDiag w).f i ((f.dec.W w).f i x) := by
  rw [toDiag_f, toDiag_f, Cx.Hom.H_cl _ (cycle_π_rept ..), f.π_comm_apply, f.rept_comm]

lemma diagComparison_comm (f : X ⟶ Y) :
    (f.diag w).comp (X.diagComparison w) = (Y.diagComparison w).comp (f.dec.gr w) := by
  ext i a
  obtain ⟨x,rfl⟩ := (X.dec.exact w).surj i a
  simp only [Cx.Hom.comp_f, AddMonoidHom.comp_apply, f.dec.π_comm_apply, diagComparison_π]
  exact f.diagSpan_comm ..

lemma qiso_dec_gr (f : X ⟶ Y)
    (h : ∀ i, Bijective ((f.gr (w-i)).H i)) :
    (f.dec.gr w).Qiso := by
  apply (Y.qiso_diagComparison w).cancel_left
  rw [← f.diagComparison_comm]
  exact ((f.diag w).qiso_of_bijective h).comp (X.qiso_diagComparison w)

end Hom

lemma range_dec_inc (i : ℤ) :
    Set.range ((X.dec.inc w).H i) = Set.range ((X.inc (w-i)).H i) := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨y,hy,rfl⟩ := cl_surj a
    have hc : (X.W (w-i)).Cycle (X.rept w i y) := by
      rw [Cx.Cycle, ← X.up_rept_d w rfl, hy.d_zero, map_zero, map_zero]
    exact ⟨_, (Cx.Hom.H_cl _ hc).trans (by rw [Cx.Hom.H_cl _ hy, X.inc_rept]; rfl)⟩

  · rintro ⟨a,rfl⟩
    obtain ⟨y,hy,rfl⟩ := cl_surj a
    let z : (X.dec.W w).E i := (X.Dec w).sub _
      ((X.mem_Dec_inc _ w rfl y).mpr (hy.map (X.π (w-i))))
    have hc : (X.dec.W w).Cycle z :=
      ((X.Dec w).cycle_iff z).mpr (hy.map (X.inc (w-i)))
    exact ⟨_, (Cx.Hom.H_cl _ hc).trans (Cx.Hom.H_cl _ hy).symm⟩

end OAI.NumberTheory.Transcendence.Deligne.WObj
