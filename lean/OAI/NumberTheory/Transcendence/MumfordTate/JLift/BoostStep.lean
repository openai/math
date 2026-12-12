module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PlusLocalSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.BoostCr

/-!
# Local transfer (effective threshold upgrade)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift
open Matrix hiding mul_inv_rev
open J Deep Groups Arith.Local

variable {p : Nat.Primes} {n : Type} [DecidableEq n] [Fintype n]
  {H : Subgroup (GQp p)}

local notation "gm" => GeneralLinearGroup.map
local notation "inc" => algebraMap ℚ_[p] (BD p)

namespace Boost

lemma unique_if_open (h : BCFixed) (o : IsOpen (H : Set (GQp p)))
    {s t : H →* GL n ℚ_[p]} (he : IsOpen (s.eqLocus t : Set H))
    (bs : BTrivial (BS p) s) (bt : BTrivial (BS p) t)
    (g : H) (hg : g.val ∈ inertia p) : s g = t g := by
  obtain ⟨X,bX,eX⟩ := bs
  obtain ⟨Y,bY,eY⟩ := bt
  let V := (s.eqLocus t).map H.subtype
  have vo : IsOpen (V : Set (GQp p)) := o.isOpenMap_subtype_val _ he
  let act (g : GQp p) := GeneralLinearGroup.map (n := n) (BD.act g).toRingHom
  have pct (g : H) : act g.val (X⁻¹ * Y) =
      X⁻¹ * (gm inc (s g) * ((gm inc (t g))⁻¹ * Y)) := by
    rw [map_mul,map_inv]
    change (gm (BD.act g.val).toAlgHom.toRingHom X)⁻¹ *
      gm (BD.act g.val).toAlgHom.toRingHom Y = _
    rw [eq_inv_mul_iff_mul_eq.mpr (eX g),eq_inv_mul_iff_mul_eq.mpr (eY g),
      mul_inv_rev, inv_inv,mul_assoc]
  have fix (g : V) : act g.val (X⁻¹ * Y) = X⁻¹ * Y := by
    rcases g with ⟨-,g,hg,rfl⟩
    change act g.val _ = _
    rw [pct,show s g = t g from hg,mul_inv_cancel_left]

  have eg : act g.val (X⁻¹ * Y) = X⁻¹ * Y := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    obtain ⟨a,ha,_,eq⟩ := (ConstRegular.st h).fixed vo ((bX.inv.mul bY).1 i j)
      (fun u => congrArg (fun z => z.val i j) (fix u))
    change BD.act g.val ((X⁻¹ * Y).val i j) = _
    rw [← eq,BD.act_alg,(mem_unram _).mp ha _ hg]
  rw [pct,mul_right_inj,← mul_assoc,mul_eq_right,mul_inv_eq_one] at eg
  exact GLmap_injective _ (inc).injective eg

lemma eqLocus_open {G : Model n} {c : Cover G} (hc : c.Good)
    {s t : H →* GL (Fin c.m) ℚ_[p]}
    (mem : ∀ g, s g ∈ c.H.pts ℚ_[p]) (mem' : ∀ g, t g ∈ c.H.pts ℚ_[p])
    (ct : Continuous s) (ct' : Continuous t)
    (same : ∀ g, c.q (s g) = c.q (t g)) :
    IsOpen (s.eqLocus t : Set H) := by
  have h := hc.isHom_Qp p
  have fin : (c.Z ℚ_[p]).Finite := (finite_z p hc).of_injOn
    (fun _ => h.map_mem_Z inc) (GLmap_injective _ (inc).injective).injOn
  let U := c.Z ℚ_[p] \ {1}
  have eq : (s.eqLocus t : Set H) = (fun g => (s g)⁻¹ * t g) ⁻¹' Uᶜ := by
    ext g
    have hz := h.inv_mul_Z ⟨mem g,same g⟩ ⟨mem' g,rfl⟩
    change s g = t g ↔ _ ∉ U
    simp [U,hz,inv_mul_eq_one]
  rw [eq]
  exact fin.sdiff.isClosed.isOpen_compl.preimage (ct.inv.mul ct')

end Boost

open Plus Boost

theorem Plus.Transfer.assemblyStep (h : BCFixed) : Transfer := by
  intro n _ _ G c b hc _ p
  refine ⟨fun o _ mem => crystalline hc.good o mem (fun _ => rfl),
    fun o _ _ mem mem' ct ct' same =>
      unique_if_open h o (eqLocus_open hc.good mem mem' ct ct' same),
    fun o le iner _ mem => of_unram_period (.st h) .st mem o le iner⟩

end OAI.NumberTheory.Transcendence.MumfordTate.JLift
