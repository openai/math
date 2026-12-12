module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Base

/-!
# Low / central / high label chart

Elementary formulas, including covariance of finite band embedding
under suitable label maps; in particular, slide.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Set Metric

variable [Digit] {ι : Type}

namespace LabelChart

abbrev Triple (B C : DigitBand ι) :=
  Labels (B.low C.lo) × Labels C × Labels (B.high C.hi)

variable {B C : DigitBand ι}

def enclose (h : C ≤ B) : Triple B C ≃ Labels B :=
  ((Equiv.refl _).prodCongr (DigitBand.finish h).split.symm).trans (B.cut C.lo).split.symm

lemma enclose_xy (h : C ≤ B) (x : Triple B C) :
    (enclose h x).xy = x.1.xy + (x.2.1.xy + x.2.2.xy) := by
  simp [enclose]

lemma grow [Finite ι] {A : Arena} (t : Therm) (h : C ≤ B) (x : A (Labels C)) :
    DigitBand.grow t h x =
    run (enclose h) (A.anchor _ t.l ⊠ x ⊠ A.anchor _ t.u) := by
  rw [enclose,run_seq,run_par,run_id]
  rfl

section
variable {κ : Type} {D E : DigitBand κ} (h : C ≤ B) (k : E ≤ D)
  (v : Labels (B.low C.lo) ≃ Labels (D.low E.lo)) (p : Labels C ≃ Labels E)
  (z : Labels (B.high C.hi) ≃ Labels (D.high E.hi))

def send : Labels B ≃ Labels D :=
  (enclose h).symm.trans ((v.prodCongr (p.prodCongr z)).trans (enclose k))

lemma send_apply (l x y) :
    send h k v p z (enclose h (l,x,y)) = enclose k (v l,p x,z y) := by simp [send]

lemma run_send [Finite ι] [Finite κ] {A : Arena} (t : Therm) (x : A (Labels C)) :
    run (send h k v p z) (DigitBand.grow t h x) = DigitBand.grow t k (run p x) := by
  rw [grow,grow,send,run_seq,run_inv,run_seq,run_par,run_par,A.run_anchor,A.run_anchor]

end

def relay (h : C ≤ B) (p : Equiv.Perm (Labels C)) : Equiv.Perm (Labels B) :=
  send h h (.refl _) p (.refl _)

lemma relay_apply (h : C ≤ B) (p : Equiv.Perm (Labels C)) (x y z) :
    relay h p (enclose h (x,y,z)) = enclose h (x,p y,z) :=
  send_apply h h (.refl _) p (.refl _) x y z

lemma run_relay [Finite ι] {A : Arena} (t : Therm) (h : C ≤ B) (p) (x : A (Labels C)) :
    run (relay h p) (DigitBand.grow t h x) = DigitBand.grow t h (run p x) := run_send ..

lemma enclose_val (h : C ≤ B) (x y z) (i : ι) :
    (enclose h (x,y,z) i).val =
      (x i).val + Digit.val ^ (B.low C.lo i).len * ((y i).val + Digit.val ^ (C i).len * (z i).val) := by
  have part {B L H : DigitBand ι} (p : B.Parts L H) (a b) :
      (p.split.symm (a,b) i).val = (a i).val + Digit.val ^ (L i).len * (b i).val :=
    DigitRing.chart_symm_val _ _ (p i).1 (a i,b i)
  simp only [enclose,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply]
  rw [part,part]

variable {κ : Type} {D : DigitBand κ}

-- cf. DigitBand.slide
def lengthEquiv (e : κ ≃ ι) (h : ∀ i, (B (e i)).len = (D i).len) :
    Labels B ≃ Labels D :=
  (Equiv.piCongrLeft _ e).symm.trans (Equiv.piCongrRight fun i =>
    (ZMod.ringEquivCongr (congrArg _ (h i))).toEquiv)

lemma lengthEquiv_val (e : κ ≃ ι) (h : ∀ i, (B (e i)).len = (D i).len)
    (x : Labels B) (i : κ) :
    (lengthEquiv e h x i).val = (x (e i)).val :=
  ZMod.ringEquivCongr_val (congrArg _ (h i)) _

section
omit [Digit]

lemma foot_len (h : C ≤ B) (i : ι) :
    (B.low C.lo i).len = ((C i).lo - (B i).lo).toNat := by
  obtain ⟨l,r⟩ := h i
  have := (C i).le
  simp only [Region.len, DigitBand.low_apply, DigitBand.lo, Region.low_hi, Region.low_lo]
  omega

lemma head_len (h : C ≤ B) (i : ι) :
    (B.high C.hi i).len = ((B i).hi - (C i).hi).toNat := by
  obtain ⟨l,r⟩ := h i
  have := (C i).le
  simp only [Region.len, DigitBand.high_apply, DigitBand.hi, Region.high_hi, Region.high_lo]
  omega

lemma shift_le (c : ι → ℤ) (h : C ≤ B) : C.shift c ≤ B.shift c :=
  fun i => ⟨by simpa using (h i).1,by simpa using (h i).2⟩

end

lemma slide_value (c : ι → ℤ) (x : Labels B) (i : ι) :
    ((B.slide c).toEquiv x i).val = (x i).val := B.slide_val c x i

lemma grow_slide [Finite ι] {A : Arena} (c : ι → ℤ) (h : C ≤ B) (t : Therm)
    (x : A (Labels C)) :
    run (B.slide c).toEquiv (DigitBand.grow t h x) =
    DigitBand.grow t (shift_le c h) (run (C.slide c).toEquiv x) := by
  have l (i) : (B.low C.lo i).len = ((B.shift c).low (C.shift c).lo i).len := by
    rw [foot_len h,foot_len (shift_le c h)]; simp
  have u (i) : (B.high C.hi i).len = ((B.shift c).high (C.shift c).hi i).len := by
    rw [head_len h,head_len (shift_le c h)]; simp
  have rel : (B.slide c).toEquiv = send h (shift_le c h) (lengthEquiv (.refl _) l)
      (C.slide c).toEquiv (lengthEquiv (.refl _) u) := by
    apply Equiv.ext; intro y
    obtain ⟨⟨a,z,b⟩,rfl⟩ := (enclose h).surjective y
    rw [send_apply]
    funext i
    apply ZMod.val_injective
    rw [slide_value, enclose_val, enclose_val]
    rw [lengthEquiv_val (.refl _) l a i, lengthEquiv_val (.refl _) u b i, slide_value, ← l]
    simp
  rw [rel,run_send]

end LabelChart

end OAI.NumberTheory.Transcendence.PeriodBounds
