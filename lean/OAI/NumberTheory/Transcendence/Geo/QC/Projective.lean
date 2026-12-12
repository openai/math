module

public import OAI.NumberTheory.Transcendence.Geo.QC.Comparison
public import OAI.NumberTheory.Transcendence.Geo.QC.Plane
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleQC
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB
public import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage
public import OAI.NumberTheory.Transcendence.Geo.QC.Push
import OAI.NumberTheory.Transcendence.Geo.QC.PSpaceProof

/-!
# Finiteness on projective schemes

* Projective-space bound from finite Čech.
* Resolve coherents by finite sums of a high negative power of
  the ample line.
* Downward induction with the twist calculation.
* Closed immersion pushforward.

Usage: e.g. `FiniteFor.sections (finite_projective f) hm` for finiteness
of sections. Use namespace functions rather than the dot-notation style in
the interface doc (the implicit binder in `FiniteFor` interferes).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open CategoryTheory Limits AlgebraicGeometry

namespace QC

lemma Cech.Good.vanish {X ι : Type} [TopologicalSpace X] [Finite ι] {U : ι → Opens X}
    {F : AbSh (TopSite X)} (h : Good U F)
    (n : ℤ) (hn : Nat.card ι ≤ n) :
    Subsingleton (F.H n) := by
  let := Fintype.ofFinite ι
  let : LinearOrder ι := WellOrderingRel.isWellOrder.linearOrder
  rw [Nat.card_eq_fintype_card] at hn
  have : Subsingleton ((cech U F).E n) := ⟨fun _ _ => ext fun s _ e => by
    have := Finset.card_le_univ s
    omega⟩
  exact (h.equiv n).surjective.subsingleton

end QC

open ModSh

namespace LineBundle.IsAmple

variable {X : Scheme.{0}} {L : X.Line} {M : ModSh X.𝒪}

lemma eventually_surjection (h : L.IsAmple) (hM : M.QC) (hf : M.FT) :
    ∀ᶠ n : ℕ in atTop, ∃ (k : ℕ)
      (p : (pi (fun _ : Fin k => L.powMod (-(n : ℤ)))).Hom M), ∀ x, Surjective (p x) := by
  have := h.compactSpace
  filter_upwards [h.eventually_generated hM hf] with n hn
  rw [← zpow_natCast, ← inv_inv (L ^ (n : ℤ)), ← zpow_neg] at hn
  obtain ⟨k,hk⟩ := GeneratedOn.finite_genOn hn isCompact_univ (fun x _ => hf.twist _ x)
  obtain ⟨s,hs,e⟩ := genOn_iff_span.mp hk
  let j (i : Fin k) : (L.powMod (-(n : ℤ))).Hom M := homOfLine (s i) (hs i)
  refine ⟨k, Hom.lsum j, fun x => LinearMap.range_eq_top.mp (top_unique ?_)⟩
  refine le_trans (e x trivial).ge (Submodule.span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  refine ⟨single (fun _ => L.powMod (-(n : ℤ))) i x (1 : X.𝒪 x), ?_⟩
  change ((Hom.lsum j).comp (single (fun _ => L.powMod (-(n : ℤ))) i)) x (1 : X.𝒪 x) = s i x
  rw [Hom.lsum_single]
  exact one_smul (X.𝒪 x) (s i x)


lemma resolution_step [IsLocallyNoetherian X] (h : L.IsAmple) (hM : M.FP) :
    ∃ (d : ℤ) (k : ℕ) (K : ModSh.{0,0,0} X.𝒪)
      (u : K.Hom (pi (fun _ : Fin k => L.powMod d)))
      (p : (pi (fun _ : Fin k => L.powMod d)).Hom M), ShortExact u p ∧ K.FP := by
  obtain ⟨n,k,p,hp⟩ := (h.eventually_surjection hM.qc hM.ft).exists
  exact ⟨_, k, _, _, p, p.shortExact_ker hp,
    FP.ker p (VB.pi fun _ => LineBundle.vb _).fp hM.qc⟩

end LineBundle.IsAmple

namespace QC

namespace Plane


variable (A ι : Type) [CommRing A] [Finite ι]

lemma ample : (twistLine A ι).IsAmple :=
  have := QuasiCompact.compactSpace_of_compactSpace (π A ι)
  (PSpace.isVeryAmple_relO1 ι (Sp A)).isAmple

variable {A ι} {M : ModSh (space A ι).𝒪}

lemma good_qc (hM : M.QC) : Cech.Good (U A) M.ab :=
  letI := Fintype.ofFinite ι
  ⟨PSpace.iSup_relChart _, fun s hs => hM.acyclicOn (affine_inter A s hs)⟩

variable (A ι) [IsNoetherianRing A]

lemma locally_noetherian : IsLocallyNoetherian (space A ι) :=
  LocallyOfFiniteType.isLocallyNoetherian (π A ι)

variable {A ι}

private theorem finite_step (n : ℤ)
    (h : ∀ K : ModSh.{0,0,0} (space A ι).𝒪, K.FP →
      letI := K.scalar (planeSections A ι)
      Module.Finite A (K.H (n+1)))
    (hM : M.FP) :
    letI := M.scalar (planeSections A ι)
    Module.Finite A (M.H n) := by
  have := locally_noetherian A ι
  obtain ⟨d, k, K, u, p, e, hk⟩ := (ample A ι).resolution_step hM
  let α := planeSections A ι
  let D (_ : Fin k) := twistModule A ι d
  let := (twistModule A ι d).scalar α
  have := (twist_cohom A ι).finite d n
  let := M.scalar α
  let := K.scalar α
  let := (ModSh.pi D).scalar α
  exact Cx.finite_middle (p.HLinear α n) (e.connLinear α rfl) (e.les.right rfl)
    (Module.Finite.equiv (piHLinear D α n).symm) (h _ hk)

end Plane

lemma descend {P : ℤ → Prop} (b : ℤ) (h : ∀ n ≥ b, P n) (s : ∀ n, P (n+1) → P n) (n : ℤ) :
    P n :=
  Int.inductionOn' n b (h b le_rfl) (fun _ _ _ => h _ (by omega))
    (fun _ _ hi => s _ (by rwa [sub_add_cancel]))

namespace Plane

variable (A ι : Type) [CommRing A] [Finite ι] [IsNoetherianRing A]

private theorem finite_small (n : ℤ) :
    ∀ M : ModSh.{0,0,0} (space A ι).𝒪, M.FP →
      letI := M.scalar (planeSections A ι)
      Module.Finite A (M.H n) := by
  induction n using descend (Nat.card ι) with
  | h n hn =>
    intro M hm
    let := M.scalar (planeSections A ι)
    have := (good_qc hm.qc).vanish n hn
    infer_instance
  | s n ih => exact fun _ => finite_step n ih

theorem finiteFor : FiniteFor (planeSections A ι) ModSh.FP := by
  intro M hm
  let := M.scalar (planeSections A ι)
  exact ⟨⟨0, fun _ => M.H_neg⟩,
    ⟨Nat.card ι, fun n e => (good_qc hm.qc).vanish n e.le⟩,
    fun n => finite_step n (finite_small _ _ _) hm⟩

end Plane


universe u
variable {X Y : Scheme.{0}} {A : Type} [CommRing A]

theorem FiniteFor.closed {f : Y ⟶ Sp A} [IsLocallyNoetherian Y]
    (h : FiniteFor f.spSections (ModSh.FP : ModSh.{0,0,u} _ → Prop))
    (i : X ⟶ Y) [IsClosedImmersion i] :
    FiniteFor (i ≫ f).spSections (ModSh.FP : ModSh.{0,0,u} _ → Prop) := by
  intro M hm
  let N := i.map𝒪.pushMod M
  let := N.scalar f.spSections
  let := M.scalar (i ≫ f).spSections
  have e : i.map𝒪.LiesOver (RingHom.id A) f.spSections (i ≫ f).spSections :=
    (i.comp_spSections f).symm
  exact (h (hm.pushMod i)).of_surjective id injective_id
    ((i.map𝒪.counitMod M).HLinear e)
    (fun n => ((i.map𝒪.isPush_counitMod M).bijective_H_closed
      (IsClosedImmersion.isClosedEmbedding i) n).2)

theorem finite_projective [IsNoetherianRing A] (f : X ⟶ Sp A) [IsProjective f] :
    FiniteFor f.spSections ModSh.FP := by
  obtain ⟨ι, _, g, _⟩ := IsProjective.embedding (f := f)
  have := Plane.locally_noetherian A ι
  rw [← prod.lift_fst f g]
  intro M hm
  exact FiniteFor.closed (Plane.finiteFor A ι) (prod.lift f g) hm

theorem CohFinite.assemblyStep : CohFinite :=
  ⟨finite_projective⟩

end QC
end OAI.NumberTheory.Transcendence
