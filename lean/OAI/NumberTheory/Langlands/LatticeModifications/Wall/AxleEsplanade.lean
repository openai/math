module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.DeputyLaw.Deputy

/-!
# Esplanade: prices from transverse samples

A convenience variant of the single-center descent criterion. Instead
of specifying prices on all frames and checking their gauge invariance,
we can check independence on approximate matches between transverse
samples.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space Scene _root_.CategoryTheory MulOpposite

variable {R : Roster} {S : Shape R} {D : Setting R}
  {F : FieldOver R.toGround} {C C' C'' : Scene S F}

def Scene.landfall (x : C.Strings) : S.Coast := fun i => (x i).map (C.residueMap i)

lemma Scene.Framed.landfall (x : C.Framed) :
    Scene.landfall x.strings = x.pilot.badge.coast := by
  rw [Badge.coast,pilot_score]
  funext i
  exact (Tags.Framed.map_string _ _).symm

lemma Scene.Framed.lands (x : C.Framed) (j : R.JAll) :
    Scene.landfall (j • x.strings) = x.pilot.badge.coast.traj j := by
  rw [← strings_smul,landfall,pilot_smul,Pilot.smul_badge,Badge.coast_smul]

/-- Test resolution relative to a beacon y: agreement deep required
only where one string is relatively close to the beacon. -/
def Parity (b : Shape.Coast S) (r s : ℝ) (x : C.Strings) (y : C'.Strings) : Prop :=
  ∀ d, 0 < d → d ≤ s →
    (CrossNear (.const (r*d)) x (b.radio F) ∨ CrossNear (.const (r*d)) y (b.radio F)) →
    CrossNear (.const d) x y

namespace Parity
variable {b : Shape.Coast S} {r s : ℝ}
  {x : C.Strings} {y : C'.Strings} {z : C''.Strings}

lemma of_cross (h : CrossNear (.const s) x y) : Parity b r s x y :=
  fun _ _ e _ => h.mono (fun _ _ => e)

lemma refl (b : Shape.Coast S) (r s : ℝ) (x : C.Strings) :
    Parity b r s x x := of_cross (.refl ..)

lemma symm (h : Parity b r s x y) : Parity b r s y x :=
  fun _ p e m => (h _ p e m.symm).symm

lemma pass (h : Parity b r s x y) {d} (p : 0 < d) (e : d ≤ s) (small : r ≤ 1)
    (near : CrossNear (.const (r*d)) x (b.radio F)) :
    CrossNear (.const (r*d)) y (b.radio F) :=
  ((h d p e (.inl near)).symm.mono (fun _ _ => mul_le_of_le_one_left p.le small)).trans near

lemma trans (h : Parity b r s x y) (h' : Parity b r s y z) (small : r ≤ 1) :
    Parity b r s x z := by
  intro d p e m
  have near := m.elim (h.pass p e small) (h'.symm.pass p e small)
  exact (h d p e (.inr near)).trans (h' d p e (.inl near))

private lemma cross_smul {d} (h : CrossNear d x y) (j : R.JAll) :
    CrossNear d (j • x) (j • y) := by
  refine ⟨?_,h.aux⟩
  intro i k
  rw [smul_lat,smul_lat]
  exact (h.lat i k).smul (.refl ..)

lemma smul (h : Parity b r s x y) {j : R.JAll} (hj : j ∈ b.stab) :
    Parity b r s (j • x) (j • y) := by
  intro d p e m
  have eq : j⁻¹ • b.radio F = b.radio F := by
    rw [← Shape.Coast.radio_traj,
      (Shape.Coast.mem_stab ..).mp (b.stab.inv_mem hj)]
  refine cross_smul (h d p e (m.imp ?_ ?_)) j <;>
    exact fun a => by simpa only [inv_smul_smul,eq] using cross_smul a j⁻¹

end Parity

def Deputizes (b : Badge S R.home) (draw : R.meadow S.Rung ⟶ S.atlas ⊤)
    (y : (residual S F).Framed) (z : R.meadow S.Rung F.ring) : Prop :=
  y.pilot.badge = b ∧
  (R.meadow S.Rung).map F.red z = Axle.zero S ∧
  y.pilot.data = draw.app z

namespace Axle
variable (a : Axle D S)

/-- There is a pinned representative of this marked string. -/
def Hosted (x : C.Strings) (d : D.Stone) : Prop :=
  ∃ (j : R.JAll) (x' : C.Framed), x'.strings = j • x ∧ a.Pinned x' (op j⁻¹ • d)

/-- Can be read from a transverse coordinate. -/
def Visits (s : ℝ) (x : C.Strings) (d : D.Stone) (z : R.meadow S.Rung F.ring) : Prop :=
  ∃ (j : R.JAll) (x' : C.Framed), x'.strings = j • x ∧ a.Pinned x' (op j⁻¹ • d) ∧
    ∃ y, Deputizes a.b a.draw y z ∧ Parity a.b.coast a.r s x'.strings y.strings

open Classical in
def fare (s : ℝ) (p : R.meadow S.Rung F.ring → ℝ) : Tariff D C := fun x d =>
  if h : ∃ z, a.Visits s x d z then p h.choose else 0

/-- Check approximate independence, also after shift if it identifies
two pinned labels. -/
structure Match (s : ℝ) (p : R.meadow S.Rung F.ring → ℝ) : Prop where
  small : a.r ≤ 1
  pos : 0 < s
  compare {y z y' z'} :
    Deputizes a.b a.draw y z → Deputizes a.b a.draw y' z' →
    ∀ {d} {j : R.JAll}, d ∈ a.window → j ∈ a.b.coast.stab → op j⁻¹ • d ∈ a.window →
      Parity a.b.coast a.r s (j • y.strings) y'.strings → p z = p z'

variable {a} {s : ℝ} {p : R.meadow S.Rung F.ring → ℝ} {z : R.meadow S.Rung F.ring}
  {d : D.Stone}

lemma Visits.hosted {x : C.Strings} (v : a.Visits s x d z) : a.Hosted x d :=
  let ⟨j,u,e,f,_⟩ := v
  ⟨j,u,e,f⟩

lemma Hosted.ofFrame {x : C.Framed} {j : R.JAll} (g : a.Pinned (j • x) (op j⁻¹ • d)) :
    a.Hosted x.strings d := ⟨_,_,Framed.strings_smul ..,g⟩

lemma Hosted.frame {x : C.Framed} (v : a.Hosted x.strings d) :
    ∃ j : R.JAll, a.Pinned (j⁻¹ • x) (op j • d) := by
  obtain ⟨j,u,e,red,label⟩ := v
  refine ⟨j⁻¹, ?_, label⟩
  rw [inv_inv, ← Framed.landfall,Framed.strings_smul, ← e,Framed.landfall, red]

lemma fare_zero {x : C.Strings} (h : ¬ a.Hosted x d) :
    a.fare s p x d = 0 := dite_eq_right (fun ⟨_,v⟩ => h v.hosted)

lemma Visits.direct {x : C.Framed} {y} (pin : a.Pinned x d) (dep : Deputizes a.b a.draw y z)
    (eq : Parity a.b.coast a.r s x.strings y.strings) :
    a.Visits s x.strings d z :=
  ⟨1,x,(one_smul ..).symm,by simpa,y,dep,eq⟩

lemma Visits.smul {x : C.Strings} (v : a.Visits s x d z) (j : R.JAll) :
    a.Visits s (j • x) (op j⁻¹ • d) z := by
  obtain ⟨k,u,e,f,dep⟩ := v
  refine ⟨k * j⁻¹,u, by rwa [mul_smul,inv_smul_smul], ?_,dep⟩
  rwa [← mul_smul, ← op_mul,mul_inv_rev,inv_inv,inv_mul_cancel_left]

lemma Match.fare {x : C.Strings} (h : a.Match s p) (v : a.Visits s x d z) :
    a.fare s p x d = p z := by
  have ex := Exists.intro z v
  rw [Axle.fare,dite_eq_left ex]
  obtain ⟨j,u,e,f,y,dep,eq⟩ := ex.choose_spec
  obtain ⟨j',u',e',f',y',dep',eq'⟩ := v
  let b := j' * j⁻¹
  have moves : b • u.strings = u'.strings := by unfold b; rw [e,e',mul_smul,inv_smul_smul]
  have k : b ∈ a.b.coast.stab := (Shape.Coast.mem_stab ..).mpr (by
    have := u.lands b
    rw [moves,Framed.landfall,f.1,f'.1] at this
    exact this.symm)
  refine h.compare dep dep' f.2 k ?_ ?_
  · unfold b
    rw [← mul_smul,← op_mul,mul_inv_rev,inv_inv,inv_mul_cancel_left]
    exact f'.2
  · have := eq.smul k
    rw [moves] at this
    exact this.symm.trans eq' h.small

lemma Match.smul (h : a.Match s p) (j : R.JAll) (x : C.Strings) (d : D.Stone) :
    a.fare s p (j • x) d = a.fare s p x (op j • d) := by
  by_cases ex : ∃ z, a.Visits s x (op j • d) z
  · obtain ⟨z,v⟩ := ex
    rw [h.fare v]
    have := v.smul j
    rw [← mul_smul, ← op_mul,mul_inv_cancel,op_one,one_smul] at this
    exact h.fare this
  have ex' : ¬ ∃ z, a.Visits s (j • x) d z := by
    rintro ⟨z,v⟩
    have := v.smul j⁻¹
    rw [inv_smul_smul,inv_inv] at this
    exact ex ⟨_,this⟩
  rw [Axle.fare,dite_eq_right ex',Axle.fare,dite_eq_right ex]

variable [DeputyLaw S]

lemma Match.compatible (h : a.Match s p)
    (good : a.Good) (near : C.TagsNear (residual S F) s) :
    a.Compatible s (a.fare s p) (a.fare s p : Tariff D C) where
  near := near
  smul := h.smul
  support _ _ ne := Hosted.frame (by_contra fun hy => ne (fare_zero hy))
  test x y d e px py ne := by
    by_contra w
    have parity : Parity a.b.coast a.r s x.strings y.strings := by
      intro δ t l m
      by_contra bad
      exact w ⟨δ,t,l,bad,m⟩
    obtain ⟨z,u,uz,ub,ud,eq⟩ := DeputyLaw.appoint a.b a.draw good.zero good.isolated
      h.pos near x px.1 a.r good.pos
    have dep : Deputizes a.b a.draw u z := ⟨ub,uz,ud⟩
    exact ne ((h.fare (Visits.direct px dep eq)).trans
      (h.fare (Visits.direct py dep (parity.symm.trans eq h.small))).symm)

lemma Match.weather (h : a.Match s p) (good : a.Good)
    {t : unitBall F.K} (ne : t ≠ 0) (small : ‖t‖ < 1)
    (le : s ≤ -Real.log ‖t‖ / 2)
    (poly : ∀ z (u : R.line F.ring) hu,
      core.proj R.p F.ring u = (t : F.ring) →
        p z = a.poly F.naturalEnv ⟨(u,z),hu⟩) :
    a.Weather t s (a.fare s p) where
  ne := ne
  small := small
  pos := h.pos
  le := le
  self := h.compatible good (.refl _ _)
  sample x d z u hu mem badge zero data proj := by
    rw [← poly z u hu proj]
    apply h.fare
    exact Visits.direct ⟨by rw [badge],mem⟩ ⟨badge,zero,data⟩ (.refl _ _ _ _)

end Axle
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
