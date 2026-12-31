module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Strong
import OAI.NumberTheory.Langlands.LatticeModifications.DeskAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.SparseGradeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Solvent
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Vault.VaultLow
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayCompose

/-!
# The raw agency
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open Lab Bays

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
variable {m : Micro} {B : ℝ} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {h : Chassis c}

open EN Real Compression _root_.Filter

variable {t : Tuner} {s : ℝ} {R : Reel c}


namespace Plain

def dry : Firepower := ⟨0,0⟩

lemma play {S L : Lab K} {G : Geo K} (p : Panel S L) (u : ℝ) (y : State G L) (z : State G p.rest) :
    p.play dry u y z = (y ⊗ₑ z) ⊗ₑ 0 := by simp [Panel.play,dry]

lemma base {S L : Lab K} (G : Geo K) (p : Panel S L) (u : ℝ) :
    p.base dry G u = 0 := by simp [Panel.base,play]

variable {w : Stock m}

abbrev panel (A : RateAtlas K) (t : Tuner) (h : Chassis c) (k : Hire w R) (j : R.Slot) :
    Panel (seat A h m R j) ((k.raw t h).letter A j) where
  pad := K.unit
  rest := A (R.rate j.1) (m.spareLab (R.Ax h j.1))
  screen := ((A (R.rate j.1)).mul m.msgLab _).symm.trans (Gate.prodUnit _).symm
  center := 0

abbrev rig {k : Hire w R} (g : R.Groups) (z : Spool A t h k) :
    Rig A t (k.raw t h) k :=
  ⟨g,z,dry,panel A t h k⟩

variable (a : Day A t h w) (k : Hire w R) (j : R.Slot)



lemma runs (hB : 0 < B) :
    (panel A t h k j).Runs dry B (R.rate j.1)
      (a.rider k j) ((k.raw t h).note a.choir j (k.film a.song j)) := by
  let r := R.rate j.1
  have p := (R.rate j.1).property
  constructor
  · intro u hu
    rw [base,beta_self]
    change |0 - _ * 0 * u| ≤ _
    rw [mul_zero,zero_mul,sub_zero,abs_zero]
    positivity
  · intro u hu
    refine ⟨(m.hum (G:=a.geo) (R.Ax h j.1)).take r, ?_⟩
    intro D
    have d : 0 ≤ D := by unfold D reach; positivity
    rw [base,play,RayBeam.dir_ray _ d]
    let x := (a.choir.sing m ((k.raw t h).msg j) (k.film a.song j)).point D r
    let y := (m.hum (R:=A) (G:=a.geo) (R.Ax h j.1)).point D r
    change dist (push (((A r).mul _ _).symm.trans (Gate.prodUnit _).symm)
      (repeated (x ⊗ₑ y))) ((repeated x ⊗ₑ repeated y) ⊗ₑ 0)^2 ≤ _
    rw [repeated_tens,push_trans,push_symm_push,push_prodUnit_symm,dist_self,
      zero_pow (by decide)]
    positivity

end Plain

variable [BT.AptAPI.{0}] [TangentAPI.{0,0}] [ResidueKit.{0}] [SpliceAPI]

namespace Stocked

variable (hs : Stocked h t m) {w : Stock m} {k : Hire w R} {g : R.Groups}
    (hk : k.RawFits g) (z : Spool A t h k)

include hs hk

private lemma license {v : Vocalist A p C} (hv : v.Valid) (ht : v.tuner = t)
    {f} (hf : ((Plain.rig g z).burner (rawCap m)).Fueled v f) :
    k.License f := by
  have := hv.scalar
  have charged : (Plain.rig g z).Charged v (rawCap m) m.coarse := {
    toValid := Band.valid (hs.strong hk) hv
    tuner := ht
    total := hk.total
    leaves := hk.leaves
    range := by
      intro j u hu
      rw [Plain.base,dist_self,zero_pow (by decide)]
      exact mul_nonneg (R.rate j.1).property.le (sq_nonneg _)
    runs := by
      intro x _ j
      exact Plain.runs (Rig.day (t:=t) v x) k j (rawCap_pos m)
  }
  exact (charged.heats.solvent hf).license (returns C) (sparseGrade hv.studio)

omit hk

private lemma price {v : Vocalist A p C} (hv : v.Valid) (ht : v.tuner = t) :
    RawPrice v.vox h m := by
  have := hv.scalar
  subst t
  intro w R k g hk u H c d fit ι _ x lo hi hx fees
  obtain ⟨z⟩ := Spool.exists_spool A v.tuner h k hk.hire
  let M := (Plain.rig g z).burner (rawCap m)
  obtain ⟨f,hf⟩ := M.exists_fueled hv
  let bot : M.Cuts v.vox := fun _ => ⊥
  apply Pays.of_push ((win H).map (M.mask f bot))
  refine (license hs hk z hv rfl hf).low bot c fit ?_ hx fees
  intro i
  have : 0 < H := (div_pos c.pos (rawCap_pos _)).trans_le c.lower
  unfold Band.Small Haze bot
  rw [genRed_bot]
  exact (gap_nonpos.mpr bot_le).trans (by positivity)

theorem rawAgency (A : RateAtlas K) : RawAgency A t h m where
  ship {w R k g} hk := by
    obtain ⟨z⟩ := Spool.exists_spool A t h k hk.hire
    refine ⟨(Plain.rig g z).burner (rawCap m), ?_⟩
    intro p C _ _ _ _ _ _ _ _ v hv ht f hf
    have := hv.scalar
    exact license hs hk z hv ht (Press.fueled _ hv hf)
  week hf e := by
    subst t
    exact {
      ready hk := (hs.strong hk).toReady
      listens hk := (hs.strong hk).listens hf
      price := by
        intro C _ _ _ _ _ _ _ D hD
        obtain ⟨q,rfl,hq⟩ := hf.represented hD
        exact price hs hq (hf.consistent hD).tuner
    }

end Stocked
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
