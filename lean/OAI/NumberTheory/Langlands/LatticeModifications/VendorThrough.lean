module

public import OAI.NumberTheory.Langlands.LatticeModifications.VendorPort
public import OAI.NumberTheory.Langlands.DensityExtension
import OAI.NumberTheory.Langlands.LatticeModifications.Vendor.Bridge.Mount.CrossSat
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Through the wind
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open Filter

namespace Lens
variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
  {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
  {X Y : B.N} {X' Y' : ∀ i, (B' i).N} {L : Lens e U e'}

lemma Pas.tints_iff
    {x : L.Cross X X'} {y : L.Cross Y Y'}
    {s : IsoA X Y} {s' : ∀ i, IsoA (X' i) (Y' i)}
    (hs : L.Pas x y s.hom (fun i => (s' i).hom))
    (p : Sb (e.eval Y)) (q : ∀ i, Sb ((e' i).eval (Y' i))) :
    (L.clasp x).Tints ((e.eval.iso s).hom.pull p)
      (fun i => ((e' i).eval.iso (s' i)).hom.pull (q i)) ↔
      (L.clasp y).Tints p q := by
  constructor <;> intro h
  · have : (L.clasp y).Tints ((e.eval.iso s).hom.push _)
        (fun i => ((e' i).eval.iso (s' i)).hom.push _) :=
      h.push hs L.scales.exact
    simpa only [IsoA.hom_epic, Mor.Epic.push_pull] using this
  · simp only [IsoA.pull_eq_push]
    exact h.push hs.inv L.scales.exact

lemma Pas.cancelIso {Z Z'} {x : L.Cross X X'} {y : L.Cross Y Y'} {z : L.Cross Z Z'}
    (s : IsoA X Y) (s' : ∀ i, IsoA (X' i) (Y' i))
    (hs : L.Pas x y s.hom (fun i => (s' i).hom))
    {f : Mor Y Z} {f' : ∀ i, Mor (Y' i) (Z' i)}
    (hf : L.Pas x z (s.hom ≫ₐ f) (fun i => (s' i).hom ≫ₐ f' i)) :
    L.Pas y z f f' := by
  simpa only [IsoA.inv_hom_seq] using hs.inv.seq hf

variable {K : Ac.{0}} [Tensor K] {G D : TFun K B.N} {G' D' : ∀ i, TFun K (B' i).N}

def From.source (f : L.From G G') {J : Ac.{0}} [Tensor J] (g : TFun J K) :
    L.From (g.seq G) (fun i => g.seq (G' i)) where
  cross X := f.cross (g X)
  map p := f.map (g.map p)
  mul X Y := (f.mul (g X) (g Y)).seq (f.map (g.mul X Y).hom)
  unit := f.unit.seq (f.map g.unit.hom)

lemma Closed.realize (h : L.Closed) (f : L.From G G') (s : TI G D)
    (s' : ∀ i, TI (G' i) (D' i)) :
    ∃ g : L.From D D', ∀ X, L.Pas (f.cross X) (g.cross X)
      (s.app X).hom (fun i => ((s' i).app X).hom) := by
  choose g hg using fun X => h.along (f.cross X) (s.app X) (fun i => ((s' i).app X).hom)
    (.of_forall fun _ => IsoA.hom_isIso _)
  refine ⟨⟨g, ?_, ?_, ?_⟩, hg⟩
  · intro X Y p
    apply (hg X).cancelIso
    simpa only [AI.natural] using (f.map p).seq (hg Y)
  · intro X Y
    apply Pas.cancelIso ((s.app X).tensor (s.app Y))
      (fun i => ((s' i).app X).tensor ((s' i).app Y)) ((hg X).tensor (hg Y))
    simpa only [STI.mul, IsoA.tensor_hom] using (f.mul X Y).seq (hg _)
  · simpa only [TI.unit] using f.unit.seq (hg _)

end Lens

namespace Costume.Spine.Wind

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
  {x : Costume E S} {s : x.Spine} {v : x.View}
  {I : Type} {T : Theme I} {y : Costume.Yearly E T}
  {t : ∀ i, (y i).Spine} {w : ∀ i, (y i).View}
  (h : s.Wind v t w) (U : UFrame I)
variable [Serre.Available.{0}]
  (hv : h.Valid U)
  (M : (h.bridge U hv).Mount)

def passage : M.lens.From s.inc h.along where
  cross X := (h.bridge U hv).home X
  map f := M.pas _ _ _ _ (M.lift_map f)
  mul X Y := M.pas _ _ _ _ (M.lift_mul X Y)
  unit := M.pas _ _ _ _ M.lift_unit

lemma passage_tints (X p q) :
    h.blow.rel ((s.port v).tag p) (fun i => (h.sees i).tag (q i)) ↔
      (M.lens.clasp ((h.passage U hv M).cross X)).Tints p q := by
  rw [h.bridge_iff U hv X p q, ← M.push, ← M.clasp_home]
  rfl

include M in
lemma tunnel (hf : h.Fidelity U) : Nonempty (h.Tunnel U) := by
  have hc : M.lens.Closed := M.closed (h.bridge_bottom U hv hf)
  obtain ⟨src, hs⟩ := hc.realize ((h.passage U hv M).source s.core) s.through h.align
  refine ⟨M.lens, rfl, hc, h.passage U hv M, src, hs, h.passage_tints U hv M, ?_, ?_⟩
  · intro X p q
    exact (h.passage_tints U hv M (s.core X) ..).trans ((hs X).tints_iff p q)
  · intro r d hg hb
    exact M.issues₂ (h.bridge_guards U hv hg) hb

end Costume.Spine.Wind

public theorem vendorKit_of [HasDenseExtensions.{0}] : VendorKit where
  tunnel h U hv hf := by
    obtain ⟨M⟩ := (h.bridge U hv).mount
    exact h.tunnel U hv M hf

end OAI.NumberTheory.Langlands.LatticeModifications
