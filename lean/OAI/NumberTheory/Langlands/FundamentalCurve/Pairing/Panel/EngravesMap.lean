module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.Engraves
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.Carries
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.MeterCompare
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.TagMap

/-! # Transporting harmonic tags -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel

open CategoryTheory Forms

variable {k : Type} [Field k] [Points k]
variable {n n' : ℕ} {K L : Kit k} {b : Bunch K.G.Z n} {b' : Bunch L.G.Z n'}
variable {B C : CommAlgCat.{0} k} {d : Deco B} {d' : Deco C} {f : B ⟶ C}
variable {F : Panel K b B} {F' : Panel L b' C} {m : Metering K} {m' : Metering L}

theorem Printed.map {r : Shift K L b b'} {x : Symbol d} (hx : F.Printed x)
    (a : F.Maps F' r f) (h : d.Hom d' f) :
    F'.Printed (Symbol.map h x) := by
  obtain ⟨I,hI⟩ := hx
  obtain ⟨J,hJ⟩ := r.word I
  refine ⟨J,?_⟩
  intro T g g' he j
  rw [Symbol.map_apply, ← Phi.map_comp, ← Phi.map_comp]
  refine hI _ _ (fun y hy => ?_) _
  have e : f (F.cut y) = F'.cut (r.f y) :=
    ConcreteCategory.congr_hom a y
  change g (f _) = g' (f _)
  rw [e,he _ (hJ _ hy)]

theorem Engraves.map [HaveOmega k] [Points.HeightAPI k] [NeZero n] [NeZero n']
    {v} {s : d.O} (h : F.Engraves m v s)
    (a : m.Valid) (a' : m'.Valid)
    {u : Route K L n n'} (c : F.Carries F' m m' u f) (hf : d.Hom d' f) :
    F'.Engraves m' (u.pullV v) (hf.omap s) := by
  obtain ⟨x,hx,px,rfl⟩ := h
  obtain ⟨r,hr,hm,rfl⟩ := c
  exact ⟨_,hx.vector_map (hm.marked a a') hr hf,px.map hr hf,(hf.omap_symbol x).symm⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel
