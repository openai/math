module

public import OAI.NumberTheory.ShaAV.SF.Jets.Wheel
public import OAI.NumberTheory.ShaAV.SF.Jets.LocalPaths
public import OAI.NumberTheory.ShaFiniteness.Jets.Mount

/- Modified from ShaFiniteness.Jets.Mount; see also credits in ShaFiniteness. -/

/-!
# Plugging scalar matrices into a workshop
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Jets
open OAI.NumberTheory.RankCircuits NSA Pas Growth

variable {q : Nat.Primes}

namespace WorkshopV
open EC

variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s) (F : Raw.Factory D.arena) (l : LayoutV u M) (S : SwitchV D.arena M) (i : u.Index)

lemma probe_both (X) :
    mount D.script W.probe X =
      mount D.script (W.both i) (hpInflate hpSnd X) := by
  rw [mount_apply, mount_apply, ← Op.inflate_ofMatrix, ← Op.inflate_subport,
    both, hpPair_snd]

lemma probe_bend (X) :
    Commute (mount D.script W.probe X) (W.bend l S i) := by
  rw [mount_apply, bend]
  exact (Op.pure_ofMatrix _).commute_inflate (W.orth_probe i).symm _

lemma probe_bend_inv (X) :
    Commute (mount D.script W.probe X) (Ring.inverse (W.bend l S i)) := by
  rw [mount_apply, bend_inv]
  exact (Op.pure_ofMatrix _).commute_inflate (W.orth_probe i).symm _

abbrev WheelIdx (D : ActDataV u) (s : ℝ) (i : u.Index) :=
  StationV u D.n s i ×ᵢ ProbeV u D.n s

@[internal] def rawMat (P : D.arena.Zone) (a : F.Path i) :
    HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K :=
  ★[j := u.j D.n s i, k := u.k D.n s]((F.table i).forward P a j k)

lemma raw_mount (P a) :
    W.raw F i P a = mount D.script (W.both i) (rawMat F i P a) := rfl

lemma bend_robust (v : FinEmb D.K q) : Robust v (W.bend l S i) :=
  ⟨W.bend_unit .., (W.bend_good ..).local v, (W.bend_inv_good ..).local v⟩

variable {i} {v : FinEmb D.K q} {P : D.arena.Zone} {a : F.Path i}

lemma raw_robust (hp : (F.table i).Site P) (h : (F.table i).LocalPath v P a) :
    Robust v (W.raw F i P a) := by
  rw [raw_mount]
  apply mount_robust
  have hj := W.late i ((F.table i).runs.and h)
  standardize with hj
  exact ⟨hj.1.forward_unit hp a _, hj.2 _⟩

lemma term_robust (hp : (F.table i).Site P) (h : (F.table i).LocalPath v P a) :
    Robust v (W.term F l S i P a) :=
  ((W.bend_robust l S i v).inverse.mul (W.raw_robust F hp h)).mul (W.bend_robust ..)

lemma ride_at (σ) (P : u.Index → D.arena.Zone) (a : F.Paths)
    (hp : ∀ i, (F.table i).Site (P i)) (h : ∀ i, (F.table i).LocalPath v (P i) (a i)) :
    At v (W.ride F l S σ P a) := by
  suffices Robust v (W.ride F l S σ P a) from this.2
  unfold ride
  induction wheelV u with
  | nil => simpa using robust_gate D.script v ((permV D l σ)⁻¹)
  | cons i _ ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc]
    exact (W.term_robust F l S (hp i) (h i)).mul ih

lemma center_at (σ) (P : u.Index → D.arena.Zone) (hp : ∀ i, (F.table i).Site (P i))
    (v : FinEmb D.K D.arena.p) :
    At v (W.ride F l S σ P F.quiet) :=
  W.ride_at F l S σ P _ hp (fun i => (F.table i).local_still (hp i) v)

end WorkshopV
end OAI.NumberTheory.ShaFiniteness.Jets
