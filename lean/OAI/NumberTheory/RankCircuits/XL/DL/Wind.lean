module
public import OAI.NumberTheory.RankCircuits.XL.DL.Column
public import OAI.NumberTheory.RankCircuits.XL.DL.Concord
public import OAI.NumberTheory.RankCircuits.XL.Sys.TyphoonLaw
public import OAI.NumberTheory.RankCircuits.XL.Auto.Spherical
public import OAI.NumberTheory.RankCircuits.XL.North.Current

/-!
# Local compatibility for packets on the sea
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset Sys North Fiber Gal


variable {p q : Primes} {b : Bay p} {V : b.packets} {y : b.sea}

theorem tone_root [Inertia] (V : b.packets) (h : q ≠ p) :
    ∃ θ : QL p, θ ^ (q.val ^ 2 - 1) = 1 ∧ inertiaTone V q = θ + θ⁻¹ := by
  obtain ⟨θ,r,t,_⟩ := (Inertia.laws b.anchor.three_le h _).eigen (V.here q)
  exact ⟨θ,r,t⟩

theorem tone_trace (h : q ≠ p) (e : b.Eigen V y) :
    loc q (tau q) • y + (loc q (tau q))⁻¹ • y = inertiaTone V q • y := by
  have c : chi p (loc q (tau q)) = 1 :=
    congrArg Units.val (cycl_unram h.symm (tau_mem _))
  rw [inertiaTone,← e,Bay.lap_apply,c,one_smul]

private theorem fr_trace (h : q ≠ p) (e : b.Eigen V y) :
    loc q (frob q) • y + q.val • (loc q (frob q))⁻¹ • y =
      (V.here q).tr (frob q) • y := by
  have c : chi p (loc q (frob q)) = q.val := cycl_frob h.symm
  change _ = V.tr (loc q (frob q)) • y
  rw [← e,Bay.lap_apply,c,Nat.cast_smul_eq_nsmul]

variable [Current]

theorem extract (n : y ≠ 0) (e : b.Eigen V y)
    (S : Submodule (QL p) b.sea) (hy : y ∈ S)
    (m : ∀ g : GQ, ∀ x ∈ S, g • x ∈ S) :
    ∃ C : Column b.H V, ∀ v, C.f v ∈ S ∧ b.Eigen V (C.f v) := by
  obtain ⟨f,mem,inj,inter⟩ := Bay.copy (S ⊓ b.deck V)
    (fun g x hx => ⟨m g x hx.1,Bay.Eigen.gq hx.2 g⟩)
    (fun _ hx => hx.2)
    (fun z => n (show y ∈ (⊥ : Submodule (QL p) b.sea) from z ▸ And.intro hy e))
  exact ⟨⟨f,inj,fun g v => (inter g v).symm⟩,mem⟩


variable [Sea]

theorem snow (b : Bay p) (h : q ≠ p) : Snow q b.H :=
  ⟨b.ice h,fun _ => b.flow.alt⟩

theorem keyed (b : Bay p) (h : q ≠ p) : ∃ S : Strings q, Keyed p b.H S := by
  apply (snow b h).keyed (tau_mem _)
  -- gem_order as in Sys/Auxiliary
  rw [← orderOf_injective (Units.coeHom _) Units.val_injective]
  exact (primitive_cycl₁_tau q).eq_orderOf.symm


/-- Unramified compatibility. -/
theorem ur (h : q ≠ p) (n : y ≠ 0) (e : b.Eigen V y)
    (u : Sph q y) : V.Ur q := by
  obtain ⟨C,hC⟩ := extract n e (stableSpace _ _ q ⊤) u
    (fun g _ m => Stable.smul m g)
  exact C.ur (snow b h) fun v => (hC v).1

/-- Absence of inertia invariants at higher new levels. -/
theorem higher (h : q ≠ p) (n : y ≠ 0) (e : b.Eigen V y)
    {r : ℕ} (hr : 2 ≤ r) (u : New q r y) : ¬ V.HasInv q := by
  obtain ⟨C,hC⟩ := extract n e (newSpace _ _ q r) u
    (fun g _ m => New.smul m g)
  exact C.high (snow b h) hr fun v => (hC v).1


variable [Inertia]

/-- Diamond relation given the packet. -/
theorem diamond_sum (h : q ≠ p) (e : b.Eigen V y)
    (s : Stable q (ball q 1) y) (u : hereK q (upper 1) • y = y) :
    jewel q • y + (jewel q)⁻¹ • y = inertiaTone V q • y := by
  obtain ⟨_,key⟩ := keyed b h
  obtain ⟨_,r,t⟩ := tone_root V h
  exact key.upper_rule r t (s.sup ((b.centered y).stable_center q)) u (tone_trace h e)

/-- Special compatibility at level one, with sign. -/
theorem sign (h : q ≠ p) (n : y ≠ 0) (e : b.Eigen V y)
    (u : New q 1 y) (s : ℤˣ) (w : Wq q 1 • y = -(s : ℤ) • y) :
    V.StSign q s := by
  have two : inertiaTone V q = 2 := by
    have d : jewel q • y = y := u.stable _ (diamond_mem _)
    apply smul_left_injective _ n
    dsimp only
    rw [two_smul,← diamond_sum h e (u.stable.mono (ball_le_flag ..))
      (u.stable _ (upper_mem_flag ..)),d,inv_smul_eq_iff.mpr d.symm]
  let S : Submodule (QL p) b.sea :=
    { carrier := {x | New q 1 x ∧ Wq q 1 • x = -(s : ℤ) • x}
      zero_mem' := ⟨New.zero, by simp⟩
      add_mem' := fun hx hy => ⟨hx.1.add hy.1, by rw [smul_add,hx.2,hy.2,smul_add]⟩
      smul_mem' := fun a _ hx => ⟨hx.1.smul a, by rw [smul_comm,hx.2,smul_comm]⟩ }
  obtain ⟨C,hC⟩ := extract n e S ⟨u,w⟩ (fun g _ hx =>
    ⟨hx.1.smul g, by rw [smul_comm,hx.2,smul_comm]⟩)
  refine C.stSign h (snow b h) s (fun v => (hC v).1.1) (fun v => ?_) two
    (fun v => fr_trace h (hC v).2)
  rw [(hC v).1.1.up_one,(hC v).1.2,Int.cast_smul_eq_zsmul,neg_smul,neg_neg]

theorem st (h : q ≠ p) (n : y ≠ 0) (e : b.Eigen V y)
    (u : New q 1 y) : V.St q := by
  have ww : Wq q 1 • Wq q 1 • y = y := by
    rw [u.stable.W_W,pow_one]
    exact b.centered y _ (Zq_mem_center _)
  by_cases w : Wq q 1 • y = y
  · exact ⟨-1, sign h n e u _ (by simpa)⟩
  · exact ⟨1, sign h (sub_ne_zero.mpr w) ((e.ga _).sub e) (u.W.sub u) _
      (by rw [smul_sub,ww]; change _ = (-1 : ℤ) • _; rw [neg_one_smul,neg_sub])⟩

theorem crosswind (h : q ≠ p) (n : y ≠ 0) (e : b.Eigen V y) :
    Crosswind b q V y :=
  ⟨ur h n e,st h n e,diamond_sum h e⟩


/-- Recover the Euler constraints needed to pass to a classical form. -/
theorem euler : Euler where
  clause {p V x} hy q h := by
    obtain ⟨b,W,y,fit,n,e,val⟩ := Current.plays hy
    have lift r (u : ∀ z, New q r (x z)) : New q r y :=
      Wave.new.mpr fun z => (SymH.new_val ..).mp (by rw [val]; exact u z)
    refine ⟨fun u => ?_,fun u s w => ?_,fun r hr u =>
      mt (fit.hasInv q).mpr (higher h n e hr (lift r u))⟩
    · have sph : Sph q y := Wave.sph.mpr
        (fun z => (SymH.sph_val ..).mp (by rw [val]; exact u z))
      refine ⟨(fit.ur q).mp (ur h n e sph),fun z => ?_⟩
      rw [← val,← SymH.val_Hec,← Wave.hec_apply,e.frob h sph,fit.trFr]
      rw [show ink p (V.trFr q) • y = V.trFr q • y from Wave.ink_smul .., ← map_smul]
      rfl
    · obtain ⟨profile,t⟩ := sign h n e (lift 1 u) s
        (Wave.ext fun z => SymH.ext (by
          rw [Wave.ga_apply,Wave.zsmul_apply,SymH.val_shift,map_zsmul,val,w]))
      refine ⟨(fit.hasInv q).mp ((Inertia.laws b.anchor.three_le h _).two_inv _ profile),?_⟩
      apply ink_injective p
      rw [← fit.trFr,map_mul,map_intCast,map_add,map_natCast,map_one]
      exact t

end OAI.NumberTheory.RankCircuits.XL.DL
