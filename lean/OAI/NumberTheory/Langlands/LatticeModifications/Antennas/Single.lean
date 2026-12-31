module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Baton
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Plain
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.FlatLaw
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-! # Following all seeding -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open _root_.CategoryTheory DG Emission Supply PIT

open Cache Cache.Freight Filter Probe

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T} {U : UFrame I} {V : UFrame J}
variable {F : Face} {m : S.Records} {n : T.Records}
variable {α : house x U F m ⟶ house y V F n}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
variable {H : Heart} {a : Pole x U F m d s H} {b : Pole y V F n d s H}

variable (f : (net x U F m).Map (net y V F n))

abbrev Solo (a : Pole x U F m d s H) (b : Pole y V F n d s H) :=
  (straight f).Yoke (a.log.pre (.id _)) b.log

abbrev unisonSolo (a : Pole x U F m d s H) : Solo (.id _) a a :=
  straight_yoke _ _

theorem unison_backed (a : Pole x U F m d s H) :
    Backed (unisonSolo a) (unisonBeat a) := by
  rintro ⟨v,h⟩ ⟨w,k⟩ i hi
  cases hi
  exact Licensed.ok (z := unisonSolo a) ⟨v,h⟩ _
    ((Germs.rep_id (x := a.rate v)).mono fun _ h _ _ => h)

variable [MintLaw] [PricingAPI] [ScannerLaw] [PrismLaw]

theorem solo
    (e : Sunny s) (hx : Powered x U F m) (hy : Powered y V F n)
    (pa : a.Lit) (pb : b.Lit) (h : Reach α) (w : LengthComplete H.C)
    (z : Solo f a b)
    (i : (pos x U F m).post α.h ≅ (pos y V F n).pre f)
    {C : Carriers α} (hi : ∀ v, C _ _ (Graph.Rep.isoAt i v))
    {g : Beat a b} (hg : Backed z g) :
    Music α C g :=
  music e hx hy pa pb h w (resolves_id _) (straight_full f) z (straight_carry f i) hi hg

theorem unison_music
    (e : Sunny s) (hx : Powered x U F m) (pa : a.Lit) (w : LengthComplete H.C)
    {C : Carriers (𝟙 (house x U F m))}
    (hi : ∀ v, C v v (DMap.objId _ _)) :
    Music (𝟙 _) C (unisonBeat a) :=
  solo (.id _) e hx hx pa pa (fun _ _ => DMap.Shows.refl _) w
    (unisonSolo a) ((pos x U F m).postIso (DMap.hId _)) hi (unison_backed a)

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
