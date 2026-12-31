module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Curl
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Board

/-!
# Layer gates, recentering and isolation at k-points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

set_option autoImplicit false

open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}


variable {D : Setting R}

/-- Closed-point properties needed in k-point calculations. -/
structure Painted (X : Space R.k) : Prop where
  distinct : Function.Injective (spot (X := X))
  closed (x : X R.home) : IsClosed ({spot x} : Set X.Pt)

variable {Z : Screen D S} {b : Badge S R.home} {y : Z.space R.home}

lemma through_gate (time : Z.t.app y = (0 : R.Coord _))
    (base : Z.base.app y = b.low Z.level) : ∃ d, gate Z b d = y := by
  obtain ⟨d,hd⟩ := Z.reading.surj (K := R.k) b.inspector ⟨y,time⟩ base
  exact ⟨d,congrArg Z.spIncl.app hd⟩

lemma finite_gate (Z : Screen D S) (b : Badge S R.home) :
    (Set.range (gate Z b)).Finite := by
  obtain ⟨r,hr⟩ := isCompact_univ.elim_finite_subcover _
    (Z.reading.lc b.inspector) (fun _ _ => Set.mem_iUnion.mpr ⟨_,rfl⟩)
  apply (r.finite_toSet.image Z.spIncl.app).subset
  rintro _ ⟨d,rfl⟩
  obtain ⟨_,hv,rfl⟩ := Set.mem_iUnion₂.mp (hr (Set.mem_univ d))
  exact ⟨_,hv,rfl⟩

lemma Painted.local_gate (pa : Painted Z.space) (b : Badge S R.home) (d : D.Stone) :
    ∃ s, IsOpen s ∧ spot (gate Z b d) ∈ s ∧
      ∀ y, spot y ∈ s → Z.t.app y = (0 : R.Coord _) →
        Z.base.app y = b.low Z.level → y = gate Z b d := by
  let v := Set.range (gate Z b) \ {gate Z b d}
  have hv : v.Finite := (finite_gate Z b).subset Set.sdiff_subset
  refine ⟨_, (hv.isClosed_biUnion (fun y _ => pa.closed y)).isOpen_compl, ?_, ?_⟩
  · intro h
    obtain ⟨x,hx,e⟩ := Set.mem_iUnion₂.mp h
    exact hx.2 (pa.distinct (Set.mem_singleton_iff.mp e).symm)
  intro y h t base
  exact not_ne_iff.mp fun ne =>
    h (Set.mem_iUnion₂.mpr ⟨y,⟨through_gate t base,ne⟩,Set.mem_singleton _⟩)

open MulOpposite

def Eligible (a : Axle D S) (d : D.Stone) : Prop :=
  d ∈ a.window ∨ d ∉ a.sat

variable {a : Axle D S}

lemma Abundant.visit [NeZero Z.level] (ab : Abundant S Z.level)
    (time : Z.t.app y = (0 : R.Coord _))
    (sh : spot (Z.base.app y) ∈ a.b.shade Z.level) :
    ∃ d, Eligible a d ∧ ∃ c hc, Z.lift 0 c (gate Z a.b d) hc (allowed_zero _) = y := by
  obtain ⟨v,hv⟩ := forget_surj (Z.base.app y)
  obtain ⟨c,hc,carries⟩ := ab a.b v (by rwa [hv])
  obtain ⟨d,ey⟩ := through_gate (b := a.b.act c hc) time (by rw [← hv,← carries]; rfl)
  rw [gate_act] at ey
  by_cases hd : d ∈ a.sat
  · obtain ⟨j,hj,w⟩ := hd
    obtain ⟨k,hk,eq⟩ := a.b.stabilizer.inv_mem hj
    have rot : gate Z (a.b.act k hk) (op j • d) = gate Z a.b d := by
      rw [← eq,gate_smul,MulOpposite.op_inv,inv_smul_smul]
    refine ⟨op j • d,.inl w,_,(hc.lower le_top).mul (hk.lower le_top),?_⟩
    refine (Z.lift_mul _ _ _ _ (hc.lower _) (hk.lower _) _).trans
      (Eq.trans (Z.lift_congr rfl rfl ?_) ey)
    rwa [gate_act] at rot
  · exact ⟨d,.inr hd,_,_,ey⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
