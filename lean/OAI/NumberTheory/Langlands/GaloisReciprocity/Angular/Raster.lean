module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Frame
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Coeff
public import OAI.NumberTheory.Langlands.PortPiece

/-!
# Winding readings from CM residue coordinates

Here `Paint.Raster` says that we can read off either the mask multiplier or
its inverse as an additive function of a representation matrix, varying the
choice of reading with side. Thus a graph reading is allowed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

open ArithmeticGeometry.Langlands

open Tiles Winding EN

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {c : Tempo} {K : Sky} {f : Frame c K} {p : c.Plan}

def Frame.Paint.Raster (w : f.Paint p) (s : Side) (b : Band)
    (ρ : ZpMatRep ℓ (AbsGal ℚ) ι) (k : ℕ) (E : GField) (label : K.G → E.G) : Prop :=
  ∃ bit : Bool, ∀ l, ∃ u : Matrix ι ι (ZMod (ℓ^k)) →+ Tint p.N,
    ∀ σ : AbsGal ℚ, ∀ (i : f.Pane s b) (z : K.Z), label z.2 = E.proj σ →
      ((f.pix s b).shape i).thick z ≠ 0 →
      let t := (w.packet s b i).β l
      u (ρ.red k σ⁻¹) = ((if bit then t⁻¹ else t : (Tint p.N)ˣ) : Tint p.N)


open _root_.MeasureTheory

lemma Frame.exists_thick {E : GField} {label : K.G → E.G} (hc : Continuous label)
    {g : E.G} (hg : g ∈ label '' f.ribbon.carrier) (s : Side) {b : Band} (hb : b.Good) :
    ∃ (i : f.Pane s b) (z : K.Z), label z.2 = g ∧ ((f.pix s b).shape i).thick z ≠ 0 := by
  obtain ⟨y, hy, hy'⟩ := hg
  have hu : ∃ᵐ z ∂K.κ, z.1.toAdd ∈ Set.Ioo b.t (b.t + b.w) ∧
      z.2 ∈ f.ribbon.carrier ∧ label z.2 = g := by
    rw [frequently_ae_iff]
    apply ne_of_gt
    apply IsOpen.measure_pos
    · exact (isOpen_Ioo.preimage (by fun_prop)).inter <|
        (f.ribbon.clopen.isOpen.inter ((isOpen_discrete {g}).preimage hc)).preimage continuous_snd
    obtain ⟨t, ht⟩ := Set.nonempty_Ioo.mpr (lt_add_of_pos_right b.t hb.wp)
    exact ⟨(Multiplicative.ofAdd t, y), ht, hy, hy'⟩
  obtain ⟨z, ⟨ht, hz, hz'⟩, e⟩ :=
    (hu.and_eventually (f.pix s b).partition.ae).exists
  have hi := (f.ribbon.thick_ne_zero hb s (z := z)).mpr ⟨Set.Ioo_subset_Ioc_self ht, hz⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e.symm.trans_ne hi)
  exact ⟨i, z, hz', hi⟩

/-- Mask tape as an additive label. -/
abbrev maskALab (N d J : ℕ) [NeZero N] : ALab finiteKit :=
  ALab.ofFinite (W N d J)

namespace Packet

variable {N d J : ℕ}

private def proj (bit : Bool) : (W N d J × W N d J) →+ W N d J :=
  if bit then AddMonoidHom.snd .. else AddMonoidHom.fst ..

private def coeff {X : Type} [AddCommGroup X] (bit : Bool) (u : Fin d → X →+ Tint N) :
    X →+ (W N d J × W N d J →+ W N d J) where
  toFun v := {
    toFun := fun x l j => u l v * proj (!bit) x l j
    map_zero' := by funext; simp
    map_add' := by intros; funext; simp [mul_add] }
  map_zero' := by apply AddMonoidHom.ext; intro; funext; simp
  map_add' := by intros; apply AddMonoidHom.ext; intro; funext; simp [add_mul]

lemma graph_eq [NeZero N] {v v' : Packet N d} (h : v.β = v'.β) :
    v.graph (J := J) = v'.graph := by
  apply Port.ext
  intro x z
  simp only [graph]
  unfold paint
  rw [h]

lemma isReading [NeZero N] (ρ : ZpMatRep ℓ (AbsGal ℚ) ι) (k : ℕ) (E : GField)
    (C : Set E.G) (v : E.G → Packet N d) (bit : Bool)
    (u : Fin d → Matrix ι ι (ZMod (ℓ^k)) →+ Tint N)
    (h : ∀ (l) (σ : AbsGal ℚ), E.proj σ ∈ C →
      let t := (v (E.proj σ)).β l
      u l (ρ.red k σ⁻¹) = ((if bit then t⁻¹ else t : (Tint N)ˣ) : Tint N)) :
    IsReading ρ k E C ((maskALab N d J).prod (maskALab N d J)) (maskALab N d J)
      (fun g => (v g).graph.piece) := by
  refine ⟨-coeff bit u, proj bit, ?_⟩
  intro σ hσ x y
  dsimp only
  rw [Port.piece_apply, Port.piece_apply, AddMonoidHom.neg_apply, ← sub_eq_add_neg]
  simp only [funext_iff]
  apply forall_congr' fun l => forall_congr' fun j => ?_
  let β := (v (E.proj σ)).β l
  change (_ - (β : Tint N) * _ = _ - (β : Tint N) * _) ↔
    (_ - u l _ * _ = _ - u l _ * _)
  rw [h l σ hσ]
  cases bit
  · rfl
  · rw [← (β⁻¹).mul_right_inj, mul_sub, mul_sub,
        Units.inv_mul_cancel_left, Units.inv_mul_cancel_left,
        ← neg_inj, neg_sub, neg_sub]
    rfl

end Packet

lemma Frame.Paint.Raster.isReading {w : f.Paint p} {s : Side} {b : Band}
    {ρ : ZpMatRep ℓ (AbsGal ℚ) ι} {k : ℕ} {E : GField} {label : K.G → E.G}
    {C : Set E.G}
    (h : w.Raster s b ρ k E label) (hc : Continuous label)
    (hC : C ⊆ label '' f.ribbon.carrier) (hb : b.Good) :
    let A := maskALab p.N c.d p.J
    ∃ r, IsReading ρ k E C (A.prod A) A r ∧
      ∀ g ∈ C, ∀ (i : f.Pane s b) (z : K.Z), label z.2 = g →
        ((f.pix s b).shape i).thick z ≠ 0 →
        (r g).port = (w.packet s b i).graph := by
  classical
  obtain ⟨bit, hu⟩ := h
  choose u hu using hu
  choose! i z he hz using fun g hg => f.exists_thick hc (hC (a := g) hg) s hb
  let v g := w.packet s b (i g)
  refine ⟨_, Packet.isReading _ _ _ _ v bit u ?_, ?_⟩
  · exact fun l σ hg => hu l σ _ _ (he _ hg) (hz _ hg)
  intro g hg j x he' hx
  obtain ⟨σ, rfl⟩ := E.surjective_proj g
  rw [Port.piece_port]
  apply Packet.graph_eq
  funext l
  have heq := Units.ext ((hu l σ _ _ (he _ hg) (hz _ hg)).symm.trans
    (hu l σ _ _ he' hx))
  cases bit
  · exact heq
  · exact inv_injective heq


lemma maskALab_annihilate {N d J : ℕ} [NeZero N] (x : maskALab N d J) :
    N • x = 0 := by
  funext l j
  change N • (x l j) = 0
  rw [nsmul_eq_mul, ← map_natCast (algebraMap (ZMod N) (Tint N)),
    ZMod.natCast_self, map_zero, zero_mul]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
