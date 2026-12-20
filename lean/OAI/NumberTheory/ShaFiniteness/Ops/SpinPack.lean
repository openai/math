module

public import OAI.NumberTheory.ShaFiniteness.Ops.Spin
public import OAI.NumberTheory.ShaFiniteness.Ops.PackLift
public import OAI.NumberTheory.ShaFiniteness.Rebuild.CreditNonneg
public import OAI.NumberTheory.ShaFiniteness.Fee.Ends

/-!
# Packing a spin

Each group in the split can be sent to reconstruction, giving a pair
of folded squares and control of their budgets.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Ops OAI.NumberTheory.RankCircuits Filter Topology Pack

lemma Gate.rename_injective (e : ℕ ↪ ℕ) : Function.Injective (rename e) := by
  intro g h eqn
  ext x i
  obtain ⟨w,rfl⟩ := e.injective.surjective_comp_right x
  rw [← Gate.rename_eval, ← Gate.rename_eval, eqn]

lemma Gate.rename_on (e : ℕ ↪ ℕ) (g : Gate) :
    (Gate.rename e g).On (Set.range e) := by
  obtain ⟨I,h⟩ := g.finite
  change g.On I at h
  exact (h.rename e).mono (Set.image_subset_range ..)

lemma Pack.ultra_le : ultra ≤ atTop := by
  rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite

namespace Model
variable {D : Script} [TapeTheory] [FlagTheory.{1}]
    {S : Model D} {e : ℕ ↪ ℕ} {p q : Nat.Primes}

lemma Silent.motion {a} (ha : S.Silent e a) (g) :
    S.motion (Gate.rename e g) a = a := by
  rw [← S.action]; exact ha.fixed _ (Gate.rename_on e g)

lemma Silent.stable {a} (ha : S.Silent e a) (g) :
    S.tape.Stable (Op.gate (Gate.rename e g)) a :=
  (ha.motion g).le

namespace Turn
variable (T : S.Turn e p q)

lemma stores : S.Stored T.hist := S.stored_charges _ _ T.active

lemma hist_silent (P) (h : ∀ a, S.Silent e a → P a.val) : T.hist.On P :=
  (S.on_charges ..).mpr fun v _ => h _ ((T.silent v).mem _)

lemma valid : S.Valid T.hist :=
  ⟨T.stores.active, T.hist_silent _ fun _ h => h.nice.toFine⟩

variable [PriceTheory]

def bin (j : T.P.Index) : S.Bin where
  H := T.hist
  lo := T.lo j
  hi := T.hi j
  a := T.delay j
  δ := T.P.mesh
  valid := T.valid
  fine_lo := (T.silent_lo j).nice.toFine
  fine_hi := (T.silent_hi j).nice.toFine
  le := T.P.lo_le_hi j
  a_nonneg := T.delay_nonneg j
  δ_nonneg := T.P.grid.mesh_nonneg
  opt_lo := T.opt_lo j
  opt_hi := T.opt_hi j
  sp := T.stores.inv
  sp_lo := S.inv _
  sp_hi := S.inv _

lemma respects (j) : (T.bin j).Respects (Gate.rename e) where
  inj := Gate.rename_injective e
  stable g := T.hist_silent _ fun _ h => h.stable g
  stable_lo g := (T.silent_lo j).stable g
  stable_hi g := (T.silent_hi j).stable g

lemma bin_mass (j) : (T.bin j).mass = T.P.mass j ⊤ := by
  rw [Paving.mass, T.P.gr_top]; rfl

lemma credits_le (f) : ∑ j, (T.bin j).credit f ≤ S.fee f := by
  have h := T.P.sum_through (fun a : S.states => S.phi T.hist f a)
  refine h.trans_le ?_
  change S.phi _ _ ⊤ - S.phi _ _ ⊥ ≤ _
  rw [S.phi_bot, sub_zero]
  exact T.valid.phi_top T.stores.inv f

end Turn

namespace Spin
variable [PriceTheory]
    {Q : VPlace D.K q → S.State} {H : S.states}
    (s : S.Spin e p Q H) (i : Bool)

def pack : Pack D where
  S _ := S.toFS
  J n := s.sel i n
  bin n j := (s.t n).bin j
  e := Gate.rename e
  respects n j := (s.t n).respects j
  m := s.m i
  pos := s.pos i
  mass := ((s.mass i).mono_left ultra_le).congr fun n => by
    simp_rw [Turn.bin_mass]; exact ((s.sel i n).sum_coe_sort _).symm
  mesh ε he := ((s.mesh.mono_left ultra_le).eventually (ge_mem_nhds he)).mono fun _ h _ => h

lemma sum_pack (n) (f : (s.t n).P.Index → ℝ) :
    ∑ j : (s.pack i).J n, f j.val = ∑ j ∈ s.sel i n, f j :=
  (s.sel i n).sum_coe_sort f

lemma credits_pack (f n) : (s.pack i).credits f n =
    ∑ j ∈ s.sel i n, ((s.t n).bin j).credit f :=
  s.sum_pack i n (fun j => ((s.t n).bin j).credit f)

lemma fits {M} (h : M ≤ S.menu) : (s.pack i).Fits M where
  sub _ := h
  bound b := ⟨S.fee _, .of_forall fun n => by
    rw [credits_pack]
    refine le_trans ?_ ((s.t n).credits_le _)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => FS.Bin.credit_nonneg ..⟩

structure Duo (M : Menu) where
  out : Bool → FS D
  menu (i : Bool) : (out i).menu = M
  r (i : Bool) : (s.pack i).Transfer (out i)

lemma duo [RebuildTheory] {M} (h : M ≤ S.menu) : Nonempty (s.Duo M) := by
  choose out menu r using fun i => RebuildTheory.rebuild _ (s.fits i h)
  exact ⟨⟨out, menu, fun i => (r i).some⟩⟩

namespace Duo
variable {s} {M : Menu} (d : s.Duo M)

lemma fees (f : Fee D) (h : f.Valid M) :
    ∑ i, s.wt i * (d.out i).fee f ≤ S.fee f := by
  have k (ε : ℝ) (he : 0 < ε) :
      ∑ i, s.wt i * (d.out i).fee f ≤ S.fee f + s.factor * (ε + ε) := by
    obtain ⟨n,hn⟩ := (eventually_all.mpr fun i =>
      (d.r i).fee (f := f) (by rwa [d.menu]) ε he).exists
    simp_rw [wt, mul_assoc, ← Finset.mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hn i) s.factor_pos.le) ?_
    simp_rw [credits_pack]
    rw [Finset.sum_add_distrib, mul_add, s.add, Fintype.sum_bool]
    exact add_le_add ((s.t n).credits_le f) le_rfl
  have h0 : Tendsto (fun ε => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa using ge_of_tendsto (tendsto_const_nhds.add ((h0.add h0).const_mul _))
    (eventually_nhdsWithin_of_forall k)

end Duo
end Spin
end Model
end OAI.NumberTheory.ShaFiniteness
