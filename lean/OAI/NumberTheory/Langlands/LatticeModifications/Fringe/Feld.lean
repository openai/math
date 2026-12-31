module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Score
import OAI.NumberTheory.Langlands.AG.GD.Discrete
import OAI.Algebra.Langlands.Resultant.TesterProof
import OAI.NumberTheory.Langlands.AG.PerfectionLocal

/-!
# Fewer equations and witness-surjectivity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space QC _root_.CategoryTheory

variable {p n d : ℕ} [Fact p.Prime]
variable {k : Type} [Field k] [ZeroCast k p]
  {X Y : Space k} {G : GD X} {H : GD Y}
  {s : GhostSystem p G n} {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
variable [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr]

local notation "Te" => WittVector.teichmuller p
local notation "V" => Lat.Vec p n

namespace Ribbon

variable {w : Stave s d} {x : X A} {y : X B}
  {ι : Type} [Fintype ι]

variable [IsAlgClosed k]

local notation "K" => CommAlgCat.of k k

lemma fewer (hw : w.Starts) (x : X K) (v : ι → Witness.Vec p n k)
    (h : d < Nat.card ι) :
    ∃ z, z ≠ 0 ∧ Witness.In ((w.atPt x).v (Fin.last d)) (Witness.mix v z) := by
  obtain ⟨t,-⟩ := Tune.exists_of_frame (w := w) fun i =>
    (Line.Frame.nonempty (w.tone i) x).some
  obtain ⟨f,hf,hp⟩ := score v hw t
  have : CharP k p := ZeroCast.charP ..
  obtain ⟨z,hz,hf⟩ := hf.fewer (CommAlgCat.Hom.hom (𝟙 K)) (by simpa using h)
  have a := hp x (𝟙 K) (by simp) z
  rw [hf] at a
  have b := a.slot_last (hw.slot ..)
  rw [air_k] at b
  exact ⟨z,hz,b⟩

end Ribbon

open Witness

variable [IsAlgClosed k] {L : Lat p n k}

lemma extra (h : L ≤ Lat.std ..) (m : L.mass = -(d:ℤ)) (v : Fin (d+1) → Vec p n k) :
    ∃ z, z ≠ 0 ∧ In L (mix v z) := by
  obtain ⟨w,hw,rfl⟩ := strip_exists (d := d) h (by simp [m])
  let P := GD.discrete ((pt k).onCore p)
  let x : ((pt k).onCore p) (CommAlgCat.of k k) := by change (pt k) _; exact default
  have : PerfectLocal p P.arr := inferInstanceAs (PerfectLocal p ((pt k).onCore p))
  have e := Ribbon.fewer (Ribbon.const_starts P w hw) x v (by simp)
  rw [Ribbon.const_atPt] at e
  change ∃ z, z ≠ 0 ∧ In ((w.base (RingHom.id k)).v _) (mix v z) at e
  simpa using e

lemma feld (h : L ≤ Lat.std ..) (m : L.mass = -(d:ℤ))
    {v : Fin d → Vec p n k} (hv : Good L v) (e) : ∃ z, In L (e - mix v z) := by
  obtain ⟨z,hz,hin⟩ := extra h m (Fin.cons (-e) v)
  rw [mix_cons, in_bole] at hin
  have h0 : z 0 ≠ 0 := by
    intro he
    rw [he, WittVector.teichmuller_zero, zero_smul, zero_add] at hin
    exact hz (funext (Fin.cases he (congrFun (hv _ hin))))
  refine ⟨(z 0)⁻¹ • (z ∘ Fin.succ), ?_⟩
  have := (bole L).neg_mem ((bole L).smul_mem (Te (z 0)⁻¹) hin)
  rwa [smul_add, ← mul_smul, ← map_mul, inv_mul_cancel₀ h0, map_one, one_smul,
    neg_add, neg_neg, ← mix_scale, ← sub_eq_add_neg] at this

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
