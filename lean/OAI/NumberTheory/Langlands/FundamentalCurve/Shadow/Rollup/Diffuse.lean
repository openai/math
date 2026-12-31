module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.ShadeReservoir
public import OAI.NumberTheory.Langlands.DiffusePencil
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.BiproWhisker

/-!
# A diffuse neutral operator

In place of diagonal matrices with distinct scalars, use shifts.
On n+1 copies of a wire of length 1/(n+1), the difference of two
independent shifts on the square has kernel injecting into the first
slice (length 1/(n+1)). Upon return it is therefore invertible.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup
open scoped Ac Topology
open ArithmeticIntersections Arith Filter

section

variable {C : Ac} [Tensor C] (n : ℕ) (Y : C)

private abbrev bus := bipro (fun _ : Fin (n+1) => Y)
private abbrev probe := bipro.proj (fun _ : Fin (n+1) => Y)

private def shift : Mor (bus n Y) (bus n Y) :=
  bipro.lift (Fin.lastCases 0 (fun i => probe n Y i.succ))

private theorem detects {Z} (k : Mor Z (bus n Y ⊗ₒ bus n Y))
    (h : k ≫ₐ shift n Y ▷ₐ bus n Y = k ≫ₐ bus n Y ◁ₐ shift n Y)
    (c : k ≫ₐ probe n Y 0 ▷ₐ bus n Y = 0) :
    k = 0 := by
  apply bipro.ext_in_wr
  intro i
  rw [Mor.zero_seq]
  induction i using Fin.induction with
  | zero => exact c
  | succ i ih =>
    have e : shift n Y ≫ₐ probe n Y i.castSucc = probe n Y i.succ := by
      rw [shift,probe,bipro.lift_proj,Fin.lastCases_castSucc]
    unfold probe at e
    rw [← e, wr_seq, ← Mor.seq_assoc, h, Mor.seq_assoc, wl_seq_wr, ← wr_seq_wl,
      ← Mor.seq_assoc, ih, Mor.zero_seq]

variable [Abel C]

private theorem shift_monic :
    (bip.lift (shift n Y ▷ₐ bus n Y - bus n Y ◁ₐ shift n Y)
      (probe n Y 0 ▷ₐ bus n Y)).Monic := by
  refine (Mor.exact_ker _).monic_iff.mpr ?_
  generalize hk : (bip.lift (shift n Y ▷ₐ bus n Y - bus n Y ◁ₐ shift n Y)
      (probe n Y 0 ▷ₐ bus n Y)).ker.incl = k
  have h := (bip.lift (shift n Y ▷ₐ bus n Y - bus n Y ◁ₐ shift n Y)
      (probe n Y 0 ▷ₐ bus n Y)).exact_ker.seq_eq_zero
  rw [hk] at h
  apply detects
  · have hi := congrArg (fun f => f ≫ₐ bip.fst) h
    simpa only [Mor.seq_assoc,bip.lift_fst,Mor.seq_sub,Mor.zero_seq,sub_eq_zero] using hi
  · simpa only [Mor.seq_assoc,bip.lift_snd,Mor.zero_seq] using
      congrArg (fun f => f ≫ₐ bip.snd) h

variable [Measured C] [TensorMeasured C] [AllLengths C]

private theorem approximate :
    ∃ (X V : C) (f : Mor X X) (g : Mor (X ⊗ₒ X) V),
      len C X = 1 ∧ len C V = ((n:ℝ)+1)⁻¹ ∧
      (bip.lift (f ▷ₐ X - X ◁ₐ f) g).Monic := by
  obtain ⟨Y,e⟩ := AllLengths.exists_len (C := C) ((n:ℝ)+1)⁻¹ (by positivity)
  have one : len C (bus n Y) = 1 := by
    rw [bus, Length.apply_bipro]
    simp [e, show (n:ℝ)+1 ≠ 0 by positivity]
  exact ⟨_, Y ⊗ₒ bus n Y, _, _, one, by rw [len_tObj,e,one,mul_one], shift_monic ..⟩

end

variable {R : Arith}

private theorem pass_monic {p : Passage UFrame.omega (fun _ => R) R}
    {X V X' V'} (a : Bridge p X X') (b : Bridge p V V')
    (f : ∀ n, Mor (X n).obj (X n).obj)
    (g : ∀ n, Mor ((X n).obj ⊗ₒ (X n).obj) (V n).obj)
    (mono : ∀ n, (bip.lift (f n ▷ₐ (X n).obj - (X n).obj ◁ₐ f n) (g n)).Monic) :
    (bip.lift (a.mor a f ▷ₐ X'.obj - X'.obj ◁ₐ a.mor a f) ((a.tensor a).mor b g)).Monic := by
  have h := (a.tensor a).mor_monic ((a.tensor a).bip b) (Eventually.of_forall mono)
  simp only [sub_eq_add_neg] at h ⊢
  rw [Bridge.mor_lift,Bridge.mor_add,Bridge.mor_neg,Bridge.mor_tMap,Bridge.mor_tMap,
    Bridge.mor_aid] at h
  exact h

private theorem stack_zero {C : Ac} [Abel C] [Measured C] {X V : C}
    {f : Mor X X} {g : Mor X V}
    (h : (bip.lift f g).Monic) (hz : len C V = 0) : f.IsIso := by
  have rank : (len C).rk f = len C X := by
    refine (len C).rk_monic (fun x y e => h ?_)
    have eg : g x = g y := by
      have hv : ∀ t : El V, t = 0 :=
        IsZeroA.iff_elements.mp (len_faithful C V hz)
      exact (hv _).trans (hv _).symm
    rw [bip.lift_apply,bip.lift_apply,e,eg]
  exact (len_faithful C).isIso_iff.mpr ⟨rank,rank⟩

public theorem Reservoir.diffuse [R.NeutralTensor] [AllLengths R.N] (h : Reservoir R) :
    ∃ X, len R.N X = 1 ∧ ∃ f : Mor X X, f.Diffuse := by
  choose X V f g hx hv mono using (fun n => approximate (C := R.N) n)
  obtain ⟨p⟩ := h.any
  let U := UFrame.omega
  have vx : Tendsto (fun i => len R.N (V i)) U.f (𝓝 0) := by
    simp_rw [hv]
    apply Tendsto.mono_left _ UFrame.omega_le_atTop
    exact (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  let Xs : NSeq U (fun _ => R) := ⟨X,1,Eventually.of_forall fun i => (hx i).le⟩
  let Vs : NSeq U (fun _ => R) := ⟨V,1,vx.eventually (ge_mem_nhds one_pos)⟩
  let a := p.bridge (NSeq.ui Xs)
  let b := p.bridge (NSeq.ui Vs)
  refine ⟨p.neutralAF Xs, tendsto_nhds_unique (p.tendsto_len_neutral Xs)
    (tendsto_const_nhds.congr fun i => (hx i).symm), a.mor a f, ?_⟩
  exact stack_zero (V := p.neutralAF Vs) (g := (a.tensor a).mor b g)
    (pass_monic a b f g mono) (tendsto_nhds_unique (p.tendsto_len_neutral Vs) vx)

