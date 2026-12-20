module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport.Orientation
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.WeakPurity
import OAI.NumberTheory.Transcendence.Deep.Et.SchPairLES
import OAI.NumberTheory.Transcendence.Geo.Topos.AbShift

/-!
# Purity for smooth pairs

We extract the pure cohomology equivalence needed for finiteness from the
local calculation. For cycle classes we'll just need the first nonzero
degree and its canonical class constructed earlier.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport

namespace Purity

section

open CxSh.truncLE
variable {T : Site} (K : CxSh T) {n : ℤ}

/-- Concentration of hypercohomology — the case of complexes pure of
a single degree. -/
lemma concentrated
    (h : ∀ i, i ≠ n → ∀ p, Subsingleton ((K.stalk p).H i)) (i : ℤ) :
    Nonempty (K.Rsections.H i ≃+ (K.H n).H (i-n)) := by
  have hι : (K.truncLE n).ι.Qiso :=
    qiso_iff.mpr fun p j hj => h j hj.ne' p
  have hp : (proj K n).Qiso := by
    -- Variant proof of RZ.qiso_proj, to avoid RZ rigidity proof import.
    intro p j
    obtain rfl | hj := eq_or_ne j n
    · exact Cx.truncLE.proj_H_bijective
    · have : Subsingleton (((AbSh.single n (K.H n)).stalk p).E j) :=
        Cx.single.subsingleton (A := (K.stalk p).H n) hj
      refine ⟨fun _ _ _ => (hι p j).1 ((h j hj p).elim ..), fun x => ⟨0,Subsingleton.elim ..⟩⟩
  exact ⟨(AddEquiv.ofBijective _ (hι.rg i)).symm.trans
    ((AddEquiv.ofBijective _ (hp.rg i)).trans ((K.H n).shiftEquiv (sub_add_cancel i n)))⟩

end

variable {X Y : Scheme.{0}} [EtIntegralBC.{1}]

lemma closed (f : Y ⟶ X) [IsClosedImmersion f] (A : AbSh.{_,1} (EtSite X))
    (h : ∀ p : X.GeomPt, p.center ∉ Set.range f → Subsingleton (A.stalk p)) (i : ℤ) :
    Nonempty (A.H i ≃+ ((EtSite.map f).pullAb A).H i) := by
  let g := EtSite.map f
  let a := (AbSh.Arrow.ofHom g (AbSh.Hom.id (g.pullAb A))).single 0
  have ha : a.Qiso := fun _ => Cx.Hom.qiso_of_bijective _ (fun _ => bijective_id)
  have out (p : X.GeomPt) (hp : p.center ∉ Set.range f) (j) :
      Subsingleton (((A.single 0).stalk p).H j) := by
    change Subsingleton ((Cx.single 0 (A.stalk p)).H j)
    have := h p hp
    obtain rfl | hj := eq_or_ne j 0
    · exact (Cx.single.HEquiv 0 (A.stalk p)).injective.subsingleton
    · have := Cx.single.subsingleton (A := A.stalk p) hj
      infer_instance
  exact ⟨AddEquiv.ofBijective _ (a.rg_qiso_of_closed_support f rfl
    (AbSh.single.boundedBelow _ _) ha out i)⟩

lemma closed' (f : Y ⟶ X) [IsClosedImmersion f] (A : AbSh.{_,1} (EtSite X)) (R : Type)
    [AddCommGroup R] (e : ∀ p : X.GeomPt, R →+ (A.stalk p))
    (hg : ∀ r, A.sheets.Global (fun p => e p r))
    (hb : ∀ p : X.GeomPt, p.center ∈ Set.range f → Bijective (e p))
    (h : ∀ p : X.GeomPt, p.center ∉ Set.range f → Subsingleton (A.stalk p))
    (i : ℤ) :
    Nonempty (A.H i ≃+ Et.cohom R Y i) := by
  obtain ⟨E⟩ := closed f A h i
  let g := EtSite.map f
  let a : (AbSh.const _ R).Hom (g.pullAb A) :=
    ⟨fun p => e (g p), Sheets.map_from_const fun r => g.pull_global (hg r)⟩
  have ha (p : Y.GeomPt) : Bijective (a.app p) := hb _ ⟨p.center,rfl⟩
  let E' := AddEquiv.ofBijective _ (a.bijective_H ha i)
  exact ⟨(E.trans E'.symm).trans
    ((AbSh.constantAsSingle _ _ 0).shiftEquivOn _ (add_zero i)).symm⟩

end Purity

variable {X Y Z : Scheme.{0}} {k : Type} [Field k] {d n : ℕ} [IsAlgClosed k]
variable [CycleClass.EtaleBundleFormula] [EtHomotopy] [EtIntegralBC.{1}]

namespace Regular

variable (z : KummerRoot n k)
  {π : X ⟶ Sp k} [LocallyOfFiniteType π] {I : X.IdealSheafData}
  (h : Regular d π I) {S : Set X} (hs : (I.support : Set X) = S)

local notation "R" => ZMod n

include z h hs

public lemma purity (f : Y ⟶ X) [IsClosedImmersion f] (hf : Set.range f = S)
    {i j : ℤ} (e : i - 2*d = j) :
    Nonempty (H R S i ≃+ Et.cohom R Y j) := by
  subst j
  have q : (complex R S).intoRsections.Qiso :=
    intoCochains_qiso (hs ▸ I.support.isClosed) _
  let E := (globalEquiv R S i).symm.trans (AddEquiv.ofBijective _ (q i))
  obtain ⟨E'⟩ := Purity.concentrated (complex R S) (Orientation.concentrated z h hs) i
  let ec (p : X.GeomPt) : R →+ (localSheaf R S (2*d)).stalk p :=
    { toFun := Orientation.frame z hs d π p
      map_zero' := by rw [← h.value_smul_fundamental, zero_smul, map_zero]
      map_add' := fun a b => by simp only [← h.value_smul_fundamental, add_smul, map_add] }
  obtain ⟨E''⟩ := Purity.closed' f (localSheaf R S (2*d)) R ec (Orientation.global z h hs)
    (fun p hp => Orientation.frame_bijective z h hs (hf.le hp))
    (fun p hp => germ_outside p (hf ▸ hp) _) (i - 2*d)
  exact ⟨(E.trans E').trans E''⟩

public lemma vanishing {i : ℤ} (hi : i < 2*d) : Subsingleton (H R S i) := by
  obtain ⟨e⟩ := h.purity z hs I.subschemeι (I.range_subschemeι.trans hs) (i := i) rfl
  have := (Et.coeff_isGE R I.subscheme).Rsections.H _ (sub_neg.mpr hi)
  exact e.injective.subsingleton

omit [EtIntegralBC.{1}] in
public lemma generator_inj (hne : S.Nonempty) :
    Injective (fun r : R => r • fundamental z π d hs) := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨p,rfl⟩ := OverPoint.center_surjective x
  intro a b e
  exact (Orientation.frame_bijective z h hs hx).1 (by
    rw [← h.value_smul_fundamental, ← h.value_smul_fundamental]
    exact congrArg _ e)

public lemma generator (hc : _root_.IsConnected S) :
    Bijective (fun r : R => r • fundamental z π d hs) := by
  have r := I.range_subschemeι.trans hs
  have : ConnectedSpace I.subscheme := by
    rw [connectedSpace_iff_univ, _root_.IsConnected,
      ← Set.image_nonempty (f := I.subschemeι),
      ← I.subschemeι.isClosedEmbedding.isInducing.isPreconnected_image, Set.image_univ, r]
    exact hc
  obtain ⟨e⟩ := h.purity z hs I.subschemeι r (sub_self _)
  let e' := e.trans (AddEquiv.ofBijective _ (Et.bijective_constClass _ _)).symm
  have := z.neZero
  rw [← Bijective.of_comp_iff' e'.bijective]
  exact Finite.injective_iff_bijective.mp (e'.injective.comp (h.generator_inj z hs hc.nonempty))

end Regular

end OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization

public theorem Purity.assemblyStep [CycleClass.EtaleBundleFormula] [EtHomotopy] [EtIntegralBC.{1}] :
    Purity where
  pure {k} _ _ {X Z U} _ π _ r c _ hX f _ hZ j _ hj {l} _ hl i := by
    have := (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp hX).1
    have := (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp hZ).1
    have h : EtaleSupport.Regular c π f.ker := EtaleSupport.Regular.ker f fun z => by
      rw [(Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp hX).2,
        (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp hZ).2]
    have hs : (f.ker.support : Set X) = Set.range f :=
      f.support_ker.trans f.isClosedEmbedding.isClosed_range.closure_eq
    obtain ⟨ζ⟩ := KummerRoot.nonempty_of_sepClosed hl
    obtain ⟨e⟩ := h.purity ζ hs f rfl (i := i) rfl
    exact ⟨(EtaleSupport.asFiber j hj).symm.trans e⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization
