module

public import OAI.NumberTheory.Langlands.GM.TorZ
public import OAI.NumberTheory.Langlands.GM.PeakOpt
public import OAI.NumberTheory.Langlands.GM.PlacedCut
public import OAI.NumberTheory.Langlands.GM.LocalZ

/-!
# Peak stabilizer and components
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

variable {a b : (Matrix ι ι ℂ)ˣ} {θ φ : Whirl G}


open LAG Set Filter
open scoped Matrix.Norms.Operator

structure Crown (G : Subgroup Aˣ) : Prop extends Placed G where
  royal : Royal G

lemma Crown.diadem (c : Crown G) : Diadem G :=
  ⟨c.royal, c.hasCut, fun _ => c.star_mem⟩

def crest (G : Subgroup Aˣ) : Subgroup Aˣ where
  carrier := {a | a ∈ G ∧ adG a (peak G) = peak G}
  mul_mem' hx hy := ⟨G.mul_mem hx.1 hy.1, by rw [adG_mul, hy.2, hx.2]⟩
  one_mem' := ⟨G.one_mem, adG_one _⟩
  inv_mem' hx := ⟨G.inv_mem hx.1, by rw [adG_inv, AlgEquiv.symm_apply_eq, hx.2]⟩

lemma crest_mem : a ∈ crest G ↔ a ∈ G ∧ Commute a.val (peak G) := by
  change (_ ∧ _ = _) ↔ _
  rw [adG_apply, Units.mul_inv_eq_iff_eq_mul]
  rfl

lemma crest_le : crest G ≤ G := fun _ h => h.1

lemma Placed.crest_placed (p : Placed G) : Placed (crest G) := by
  apply Placed.of_star
  · have hr : Regular ℂ (fun a : Aˣ => adG a (peak G)) :=
      (regular_id.units_val.mul regular_const).mul regular_id.inv.units_val
    exact p.closed.inter (zClosed_singleton.preimage hr)
  · intro a ha
    rw [crest_mem] at ha ⊢
    refine ⟨p.star_mem ha.1, ?_⟩
    have e := congrArg Matrix.conjTranspose ha.2.eq
    rw [conjTranspose_mul, conjTranspose_mul, peak_adj] at e
    exact e.symm

lemma Crown.crest_tangent (c : Crown G) (hx : Tangent (crest G) X) :
    ∃ z : Ht G, dHt z = X := by
  have d := derivAd X (peak G) 0
  have e : (fun t : ℂ => adG (uexp (t•X)) (peak G)) = fun _ => peak G :=
    funext fun t => (hx t).2
  rw [e,zero_smul,uexp_zero,adG_one] at d
  have ht := hx.mono crest_le
  exact c.hasCut.exists_ht ht (central_summit c.diadem ht
    (sub_eq_zero.mp (d.unique (hasDerivAt_const ..))).symm)

lemma Crown.crest_comp (c : Crown G) :
    idComp ℂ (crest G) = (torPoint (G := G)).range := by
  apply le_antisymm
  · suffices (idComp ℂ (crest G) : Set Aˣ) ⊆ zClosure ℂ (range (torPoint (G := G))) from
      fun _ h => tor_zclosure G (this h)
    apply c.crest_placed.local_z
    filter_upwards [c.crest_placed.hasCut.eventually_exp] with x hx using fun h => by
      obtain ⟨X,ht,rfl⟩ := hx h
      obtain ⟨z,rfl⟩ := c.crest_tangent ht
      exact ⟨_,torPoint_exp z⟩
  · rintro _ ⟨t,rfl⟩
    obtain ⟨z,rfl⟩ := expTor_surjective t
    rw [torPoint_exp]
    apply Tangent.exp_comp
    intro s
    rw [crest_mem, ← map_smul, ← torPoint_exp]
    refine ⟨c.hasCut.tor_mem _, ?_⟩
    rw [val_torPoint,peak,dHt_eq,Commute,SemiconjBy,diagonal_mul_diagonal,diagonal_mul_diagonal]
    simp only [mul_comm]

lemma Crown.crest_rep (c : Crown G) {x} (hx : x ∈ G) :
    ∃ a ∈ crest G, x * a⁻¹ ∈ idComp ℂ G := by
  let K : Subgroup Aˣ := G ⊓ unitaryGrp ι
  let S := (K : Set Aˣ) ∩ (fun a => x * a⁻¹) ⁻¹' (idComp ℂ G : Set Aˣ)
  have cp : IsCompact S :=
    c.isCompact.inter_right (c.id_comp.closed.isClosed.preimage
      (continuous_const.mul continuous_id.inv))
  have ne : S.Nonempty := by
    obtain ⟨b, hb, he⟩ := component_rep c.closed (s := ↑K) (fun _ h => h.1) c.dense (G.inv_mem hx)
    rw [inv_inv] at he
    exact ⟨b⁻¹, K.inv_mem hb, show x * b⁻¹⁻¹ ∈ _ by rwa [inv_inv]⟩
  have hc : Continuous (peakCorr G) := by
    unfold peakCorr; simp only [adG_apply]; fun_prop
  obtain ⟨a,⟨ha,hax⟩,hm⟩ := cp.exists_isMaxOn ne hc.continuousOn
  refine ⟨a, ⟨ha.1, peakOpt c.diadem ha.1 ?_ ?_⟩, hax⟩
  · rw [adG_apply, ← mem_unitaryGrp.mp ha.2, conjTranspose_mul, conjTranspose_mul,
      peak_adj, conjTranspose_conjTranspose, mul_assoc]
  · intro X ht hX t
    have hu : uexp ((t:ℂ) • X) ∈ unitaryGrp ι := by
      rw [mem_unitaryGrp, ← uexp_neg, val_uexp,val_uexp, ← exp_conjTranspose]
      simp [hX]
    apply hm
    refine ⟨K.mul_mem ⟨ht _, hu⟩ ha, ?_⟩
    change x * _ ∈ idComp ℂ G
    rw [_root_.mul_inv_rev, ← mul_assoc]
    exact (idComp ℂ G).mul_mem hax ((idComp ℂ G).inv_mem (ht.component _))
