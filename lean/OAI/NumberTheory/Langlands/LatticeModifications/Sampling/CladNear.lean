module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.FoamMixed

/-! # Tube comparison between two clad families -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall UFrame Filter _root_.CategoryTheory
open scoped Ultra Pallet

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {I : Type} {U : UFrame I} (T : TwoStage F U)

attribute [local instance] perfAO
open Shape

open Scene _root_.OAI.NumberTheory.Langlands.Witt _root_.Topology
variable {C' : Scene S F}
variable {T}

lemma redNear_of_badge (x : C.Tune F.osc) (y : C'.Tune F.osc) (m : ℤ)
    (h : ∀ i, (Gauge.matrix (x.toFramed.pilot.badge.g i) -
        Gauge.matrix (y.toFramed.pilot.badge.g i)).Fil m) :
    x.RedNear y m := by
  intro i e j k
  let v := Frame.red R.p F.K ((Gauge.matrix (x.close i) - Gauge.matrix (y.close i)) e j k)
  change v.Fil m
  have he : (Laurent.map F.resEquiv.symm.toRingHom v).Fil m := by
    unfold v
    change (F.residueFrame ((_ - _) : F.Frame)).Fil m
    rw [map_sub]
    have a := h i
    rw [Framed.pilot_g,Framed.pilot_g] at a
    exact a e j k
  have f := he.map F.resEquiv.toRingHom
  rwa [← RingHom.comp_apply,← Laurent.map_comp,RingEquiv.toRingHom_comp_symm_toRingHom,
    Laurent.map_id] at f


variable {x : I → C.Tune F.osc} {y : I → C'.Tune F.osc}
         {z : Badge S T.AO}
         (hx : Clad T (fun i => (x i).toFramed) z)
         (hy : Clad T (fun i => (y i).toFramed) z)
include hx hy

lemma Clad.redNear (m : ℤ) : ∀ᶠ i in U.f, (x i).RedNear (y i) m := by
  obtain ⟨a,e,h⟩ := hx.fine
  obtain ⟨b,f,k⟩ := hy.fine
  have r (j) := rat_ult_fil U (x := a.g j) (y := b.g j)
    (by rw [←Badge.map_g,←Badge.map_g,h,k]) m
  filter_upwards [eventually_all.mpr r] with i g
  exact redNear_of_badge _ _ _ fun j => by rw [← e i,← f i]; exact g j

lemma Clad.align [TubeAPI] {b : ℤ}
    (h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C.TagsNear C' δ ∧
      ∀ᶠ i in U.f, (x i).Denom δ b)
    (m : ℕ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ i in U.f,
      ∃ y', (y i).HighShift y' m ∧ y'.mer.Agrees (x i).mer δ := by
  obtain ⟨n,cmp⟩ := TubeAPI.compare S b m
  filter_upwards [h, self_mem_nhdsWithin,
    (foam_dataMod T n (hy.data.trans hx.data.symm)).filter_mono nhdsWithin_le_nhds]
      with δ g d k
  filter_upwards [g.2,k,hy.redNear hx n] with i den data red
  obtain ⟨_,s,u,_⟩ := cmp d g.1 den data red
  exact ⟨_,s,u⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
