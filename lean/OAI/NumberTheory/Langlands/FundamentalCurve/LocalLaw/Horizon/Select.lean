module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Separate
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Carry

/-!
# Select a rose and restrict the angular action

We use the row at a cut. A nonmoving petal kills the row,
so terms supported there don't contribute to the quadratic.
This gives a moving rose with nonzero angular tuple.
We restrict to the Hilbert span of its ranges and get the
quadratic for the restriction to this rose.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open GroupTheory.Langlands

open Kernel Set Filter Topology LieAlg
open scoped RealInnerProductSpace Analysis.Langlands.Frobenius
attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {S : UDual G → Prop} {d : UDual G → ℝ} {H : Set G}
variable {X : UDual G} {c b : Cut G} {A B : Rose G}

variable {f : G → ℝ} [T2Space G]

lemma Safe.mute (s : Safe S H f) (o : OnCut c X) (a : A.Visible c)
    (k : ¬A.Moving H) (x) :
    row X f * o.diff (a.p.up x) = 0 := by
  refine (spins_rose a o).fixed (row X f) (fun g => ?_) x
  have m : A.a g⁻¹ ∈ H := by by_contra h; exact k ⟨_,h⟩
  have e := row_right X s.continuous (A.a g⁻¹)
  rw [show (fun x => f (x * A.a g⁻¹)) = f from funext (s.fixed _ m),
    map_inv A.a, inv_inv] at e
  exact e.symm

private def nullspace (o : OnCut c X) (T : X.Mat) :=
  LinearMap.ker ((LinearMap.mulLeft ℝ T).comp o.diff.toLinearMap)

variable {M : Gear S d} {v : M.V} {n : ℕ} {z : Fin n → LieAlg c.H}

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
private lemma center (hc : c.Detected S) (p : Packet (M.j c) v z)
    (i x) (hx : Central x) : ⟪x,z i⟫ = 0 :=
  p.mute x (by rw [angular_central (M.angular _ hc) hx]; rfl) i

private lemma silent (p : Packet (M.j c) v z) (a : A.Visible c)
    (k : ∀ x, wheel M a x v = 0) (i) : a.p.down (z i) = 0 :=
  inner_self_eq_zero.mp ((p.push _).mute _ (k _) i)

variable [IdealLift.{0,0}]

lemma select (P : Peak S d H) (M : Gear S d) :
    ∃ (c : Cut G) (A : Rose G) (a : A.Visible c),
      c.Detected S ∧ A.Moving H ∧ wheel M a ≠ 0 := by
  obtain ⟨f,s,X,ne,hd⟩ := P.moving
  have hx := s.support X ne
  obtain ⟨c,hc,⟨o⟩⟩ := exists_cut hx
  obtain ⟨v,vn⟩ := exists_ne (0 : M.V)
  obtain ⟨n,z,p⟩ := exists_packet (M.j c) v
  by_contra! k
  have h : row X f * pulse (M.j c) o.diff v = 0 := by
    rw [p.energy,Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro i _
    have q : row X f * o.diff (z i) = 0 := by
      refine Rose.cover (nullspace o (row X f)) (z i) (center hc p i) (fun A a => ?_)
      by_cases m : A.Moving H
      · exact Or.inr (silent p a (fun _ => by rw [k _ _ _ hc m];rfl) i)
      · exact Or.inl (s.mute o a m)
    rw [← mul_assoc,q,zero_mul]
  rw [pulse_cut M hc hx,mul_smul_comm,mul_one, smul_eq_zero] at h
  rcases h with h|h
  · rw [neg_mul,neg_eq_zero] at h
    exact (by positivity : d X * (d X+1)*‖v‖^2 ≠ 0) h
  exact ne h

variable [RowPW G]

/-- The non-rose part of any packet element kills the row. -/
private lemma off (P : Peak S d H) (s : Safe S H f) (hc : c.Detected S)
    (o : OnCut c X) (a : A.Visible c) (m : A.Moving H)
    (hv : v ∈ cog (wheel M a)) (p : Packet (M.j c) v z) (i) :
    row X f * o.diff (z i - a.p.up (a.p.down (z i))) = 0 := by
  refine Rose.cover (nullspace o (row X f)) (z i - a.p.up (a.p.down (z i))) ?_ ?_
  · intro x hx
    rw [inner_sub_right,center hc p i x hx, real_inner_comm]
    have h := a.p.down_zero.mp (a.p.down_central hx) _ (a.p.mem (a.p.down (z i)))
    rw [h,sub_self]
  · intro B b
    by_cases k : B.Moving H
    · right
      by_cases e : a.p.bed = b.p.bed
      · rw [b.p.down_zero, ← e, ← a.p.down_zero,map_sub,a.p.down_up,sub_self]
      have mute y : wheel M b y v = 0 :=
        cog_kill _ (fun x => separate M P hc a b e m k x y) hv
      rw [map_sub, silent p b mute, b.p.separate _ (Ne.symm e),sub_self]
    · exact Or.inl (s.mute o b k)

omit [IdealLift] [RowPW G] in
private lemma shift (o : OnCut c X) (a : A.Visible c) (T : X.Mat)
    (g : A.A) (x : LieAlg c.H)
    (n : T * o.diff (x - a.p.up (a.p.down x)) = 0) :
    T * A.rep X g * (o.diff x * o.diff x) =
      T * A.rep X g * (o.diff (a.p.up (a.p.down x)) * o.diff (a.p.up (a.p.down x))) := by
  let y := a.p.down x
  let U := T * A.rep X g
  let W := o.diff (x-a.p.up y)
  let L := o.diff (a.p.up y)
  have h z : Commute (o.diff (a.p.up z)) W :=
    a.p.commutes _ (by rw [map_sub,a.p.down_up]; exact sub_self _) z
  have k : Commute W (A.rep X g) :=
    (spins_rose a o).commutes _ (fun z => (h z).symm) _
  have uw : U * W = 0 := by
    change T * W = 0 at n
    unfold U
    rw [mul_assoc, ← k.eq, ← mul_assoc, n,zero_mul]
  have e : o.diff x = W + L := by dsimp [W,L]; rw [map_sub,sub_add_cancel]
  have c : L * W = W * L := h y
  change U * _ = U * (L*L)
  rw [e,add_mul,mul_add L,c,mul_add U,mul_add U (W*L),
    ← mul_assoc U W, ← mul_assoc U W,uw, zero_mul,zero_mul,zero_add,zero_add]

private lemma carries_at (P : Peak S d H) (s : Safe S H f) (hc : c.Detected S)
    (hx : S X) (o : OnCut c X) (a : A.Visible c) (m : A.Moving H) :
    Carries (cogWheel (wheel M a)) (A.rep X) (d X) (row X f) := by
  refine ⟨_,spins_rose a o, fun v g => ?_⟩
  obtain ⟨_,z,p⟩ := exists_packet (M.j c) (v:M.V)
  trans row X f * A.rep X g * pulse (M.j c) o.diff (v:M.V)
  · have k : Packet (cogWheel (wheel M a)) v (fun i => a.p.down (z i)) := p.push a.p.down
    rw [k.energy,p.energy,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ =>
      (shift o a _ g _ (off P s hc o a m v.property p i)).symm)
  · rw [pulse_cut M hc hx,mul_smul_comm,mul_one]
    rfl

lemma carries (P : Peak S d H) (hc : c.Detected S)
    (a : A.Visible c) (m : A.Moving H) (s : Safe S H f)
    (ne : row X f ≠ 0) :
    Carries (cogWheel (wheel M a)) (A.rep X) (d X) (row X f) := by
  have hx := s.support X ne
  obtain ⟨_,hb,⟨e⟩,⟨o⟩⟩ := with_cut hc hx
  rw [← wheel_finer M hc hb e]
  exact carries_at P s hb hx o _ m

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
