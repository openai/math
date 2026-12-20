module
public import OAI.NumberTheory.RankCircuits.Crystal.Tread
public import OAI.NumberTheory.RankCircuits.Crystal.Hoist

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA

variable {E : EC.Env}

namespace Gear
open EC Square

def drive (u : Job E) (i : Focus u.K) (A : Square (Forecast.gust E i.p).Order) :
    Wire.Duo u →+ Wire.Duo u where
  toFun x j := Forecast.grow u i (A j 0) (x 0) + Forecast.grow u i (A j 1) (x 1)
  map_zero' := by funext; simp
  map_add' := by intros; funext; simp; abel

lemma via (u : Job E) (i : Focus u.K)
    (ψ : (Forecast.gust E i.p).Order →+* Module.End ℤ (Grid u.d))
    (h : ∀ α x, ψ α x = Forecast.grow u i α x)
    (A : Square (Forecast.gust E i.p).Order) :
    drive u i A = (act ψ A).toAddMonoidHom := by
  apply AddMonoidHom.ext; intro x
  funext j; change _ = act ψ A x j; rw [act_apply,h,h]; rfl

end Gear

open Square Igneous

@[internal] def motor (i : Iris E) (A : OreM (gust E i.p)) : CoupleEnd E :=
  ★[u := job E](Gear.drive u i A)

/-- Low spatial shear. -/
@[internal] def keel (i : Iris E) (α : Ore (gust E i.p)) : CoupleAut E :=
  ★[u := job E](Wire.inclineBy (Forecast.grow u i α))

variable (i : Iris E)

lemma motor_apply (A x j) :
    Ucap (motor i A) x j = grow i (A j 0) (x 0) + grow i (A j 1) (x 1) := by
  standardize; rfl

variable [inst : PlaceAPI] (hp : TestPrime E i.p)
include hp

lemma motor_mul (A B x) : Ucap (motor i (A*B)) x = Ucap (motor i A) (Ucap (motor i B) x) := by
  standardize with hp
  obtain ⟨ψ,g⟩ := (Forecast.viable _ i hp).1
  rw [Gear.via _ _ ψ g,Gear.via _ _ ψ g,Gear.via _ _ ψ g,map_mul]; rfl

lemma motor_ramp (α x) :
    Ucap (motor i (incline α)) x = caper (-keel i α) x := by
  standardize with hp
  obtain ⟨ψ,g⟩ := (Forecast.viable _ i hp).1
  rw [Gear.via _ _ ψ g]
  funext j
  change act ψ (ramp α) x j = ![_,_+_] j
  fin_cases j <;> simp [act_apply,ramp,g,add_comm]

lemma motor_hoists {a b} (h : Adjacent a b) (u f) :
    Hoists h (motor i (tread E (gust E i.p) u f)) := by
  unfold tread
  generalize shoeLeather .. = w
  standardize with hp
  obtain ⟨ψ,g⟩ := (Forecast.viable _ i hp).1
  rw [Gear.via _ _ ψ g]
  exact Wire.unravels_exists ..

omit hp inst

lemma keel_neg (α) : keel i (-α) = -keel i α := by
  standardize
  apply AddEquiv.ext; intro x
  change ![_,_-Forecast.grow _ i (-α) _] = ![_,_+Forecast.grow _ i α _]
  simp [Forecast.grow]; abel

lemma keel_real (k : ℤˢ) :
    keel i (k • 1) = inclineBy (EC.zscale k) := by
  standardize; simp [Forecast.grow]

lemma keel_remote (k : ℤˢ) :
    keel i (k • gen _) = inclineBy (EC.gridComp (EC.zscale k) (EC.gridEnd (ice i))) := by
  standardize; simp [Forecast.grow,Burst.gen]; rfl

@[internal] def rodder (u : ℝˢ) (r : Hy Bool) (θ : ℝˢ) (i : Iris E) :=
  keel i (slantOre (gust E i.p) u r θ)

@[internal] def clutch (u : ℝˢ) (f : Foot) (i : Iris E) :=
  motor i (tread E (gust E i.p) u f)

lemma caper_inv (f : CoupleAut E) (x) : caper f (caper (-f) x) = x := by
  standardize; exact f.apply_symm_apply _

include hp inst in
lemma motor_hike (u f θ θ' x) :
    caper (rodder u (src f) θ i) (Ucap (motor i (hike E (gust E i.p) u f θ θ')) x) =
      Ucap (clutch u f i) (caper (rodder u (dst f) θ' i) x) := by
  unfold rodder clutch hike
  rw [motor_mul i hp, motor_mul i hp, motor_ramp i hp,caper_inv,motor_ramp i hp,
    keel_neg,show ∀ f : CoupleAut E, - -f = f by standardize; exact fun _ => neg_neg _]

lemma onCord_apply (U : CoupleEnd E) (v j) : onCord U v j = Ucap U (v j) := by standardize; rfl

end OAI.NumberTheory.RankCircuits.Crystal.Deck
