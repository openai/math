module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Hue
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.Feather

/-! Economic width calculations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

variable {Q : Ministry.Floor r h e} {paint : Worth.Paint S r}
variable {d : Bool} {x y : Qty} {j k : ℝ} {f : e.P.O.Fee}

lemma Yaw.supports (w : Yaw Q d y f) : r.F.supports y :=
  w.white.supports.mono (Face.onSlots_subset ..)

lemma Yaw.smul (w : Yaw Q d y f) (v : e.Valid) {t : ℚ} (ht : 0 < t) :
    Yaw Q d (t • y) ((t:ℝ) • f) where
  white :=
    ⟨fun c hc => by rw [Pi.smul_apply,w.white.supports _ hc,smul_zero],
     fun c => mul_nonneg ht.le (w.white.nonneg _),
     fun _ k => (w.white.positive _ k).imp fun _ => mul_pos ht⟩
  live := by
    rw [map_smul,map_rat_smul,← Rat.cast_smul_eq_qsmul ℝ]
    exact w.live.smul v.province.sound (Rat.cast_pos.mpr ht)

lemma Fund.valid (z : Fund Q paint d f x j) : e.P.O.Valid f := by
  rcases z with ⟨rfl,_⟩|⟨_,_,_,_,w⟩
  · exact .zero
  · exact w.live.valid

lemma here_nn (r : PIT.Station I) {x} (h : 0 ≤ x) : 0 ≤ r.here x :=
  fun _ => Rat.cast_nonneg.mpr (h _)
lemma white_add (w : r.F.White x) (s : r.F.supports y) (n : 0 ≤ y) : r.F.White (x+y) :=
  ⟨fun c hc => by rw [Pi.add_apply,w.supports c hc,s c hc,add_zero],
   add_nonneg w.nonneg n,
   fun _ h => (w.positive _ h).imp fun _ q => add_pos_of_pos_of_nonneg q (n _)⟩

lemma gross_zero (v : e.Valid) (h : Hue Q paint) (u : r.F → ℝ) :
    e.O.gross (paint (u,0)) = 0 := by
  refine (v.usable.gross _).trans ?_
  rw [ClockData.PeakWidth.raw, h.ap, ClockData.contact, zero_pow h.dim.ne', zero_mul]

lemma push_wide (v : e.Valid) (h : Hue Q paint) {z}
    (w : e.O.wide z) {u} (n : 0 ≤ u) : e.O.wide (z + paint (u,0)) :=
  (v.wide _).mpr (((v.wide _).mp w).add_flat v.rate.le
    (h.ap _) (h.left n) (h.right n) (h.band n))

lemma Broad.plus (b : Broad e r paint x j) (s : r.F.supports y) (n : 0 ≤ y)
    (v : e.Valid) (h : Hue Q paint) : Broad e r paint (x+y) j := by
  refine ⟨white_add b.white s n,b.pos,?_⟩
  rw [map_add]
  simpa only [← map_add,Prod.mk_add_mk,add_zero] using push_wide v h b.wide (here_nn r n)

lemma Fund.broad (f0 : Fund Q paint d f x j) (v : e.Valid) (h : Hue Q paint) :
    Broad e r paint x j := by
  rcases f0 with b|⟨_,_,rfl,b,w⟩
  · exact b.2
  · exact b.plus w.supports w.white.nonneg v h

lemma Broad.lower (b : Broad e r paint x j) (hk : 0 < k) (l : k ≤ j)
    (v : e.Valid) (h : Hue Q paint) : Broad e r paint x k := by
  let t := k/j
  have w : e.O.wide (t • paint (r.here x,j)) :=
    v.usable.sound.wide_smul b.wide (div_pos hk b.pos)
  refine ⟨b.white,hk,?_⟩
  have m : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one b.pos).mpr l)
  have n : 0 ≤ (1-t) • r.here x := fun _ => mul_nonneg m (here_nn r b.white.nonneg _)
  have d := push_wide v h w n
  have eq : t • (r.here x,j) + ((1-t) • r.here x,0) = (r.here x,k) := by
    rw [Prod.smul_mk,Prod.mk_add_mk,add_zero,← add_smul,add_sub_cancel,one_smul,
      smul_eq_mul,div_mul_cancel₀ _ b.pos.ne']
  rwa [← map_smul,← map_add,eq] at d

lemma Broad.open_up (b : Broad e r paint x j) (v : e.Valid) :
    ∀ᶠ k in 𝓝 j, Broad e r paint x k := by
  have t := (paint.continuous_of_finiteDimensional.comp
    ((continuous_const (y := r.here x)).prodMk continuous_id)).continuousAt
    (x := j)
  filter_upwards [lt_mem_nhds b.pos, t.eventually (((v.wide _).mp b.wide).eventually)] with
    k p w using ⟨b.white,p,(v.wide _).mpr w⟩

lemma Fund.open_up (f0 : Fund Q paint d f x j) (v : e.Valid) :
    ∀ᶠ k in 𝓝 j, Fund Q paint d f x k := by
  rcases f0 with ⟨e,b⟩|⟨u,y,t,b,w⟩
  · exact (b.open_up v).mono fun _ z => .inl ⟨e,z⟩
  · exact (b.open_up v).mono fun _ z => .inr ⟨_,_,t,z,w⟩

lemma Fund.lower (f0 : Fund Q paint d f x j) (hk : 0 < k) (l : k ≤ j)
    (v : e.Valid) (h : Hue Q paint) : Fund Q paint d f x k := by
  rcases f0 with ⟨e,b⟩|⟨u,y,t,b,w⟩
  · exact .inl ⟨e,b.lower hk l v h⟩
  · exact .inr ⟨_,_,t,b.lower hk l v h,w⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
