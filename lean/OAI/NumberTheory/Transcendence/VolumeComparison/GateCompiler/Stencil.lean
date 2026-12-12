module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.GeodesicRecipe
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Scope
import all OAI.NumberTheory.Transcendence.Schanuel.Pairing.Evaluation

-- reuse private read_chain

/-!
# Compiling geodesic expressions

Quantitative approximation by lattice terms with the same leaf alphabet plus a
reference input. Uniform for through-cloud data. Adapted from
`OAI.NumberTheory.Transcendence.Schanuel.Pairing.Read` (mesh compilation and sealing; see also `Pairing.ExprApprox`);
unlike there we also have interpolation times varying with the cloud index.
Credits as in `Plan`.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice CAT PeriodBounds Filter Topology
open scoped unitInterval

variable {ι : Type} {α W : Type*} [Lattice W] [Book W]

namespace Stencil

/-! ### Basic sheet operations -/

public lemma size_chain {p : ℕ → Pairing.Term α} {m : ℕ}
    (h : ∀ i, (p i).size = m) (n : ℕ) :
    (Pairing.Term.chain p n).size = (n + 1) * m := by
  induction n with
  | zero => simp [Pairing.Term.chain, h]
  | succ n ih =>
    rw [Pairing.Term.chain, Pairing.Term.size, h, ih]
    ring

public lemma all_chain {p : ℕ → Pairing.Term α} {n : ℕ} {P : α → ℝ → Prop}
    (h : ∀ i ≤ n, (p i).All P) :
    (Pairing.Term.chain p n).All P := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => exact ⟨h _ le_rfl, ih fun _ l => h _ (Nat.le_succ_of_le l)⟩

variable (U : Ultrafilter ι) (f : α → W)

private lemma play_chain (p : ℕ → Sheet ι α) (n : ℕ) :
    Sheet.play U f (Pairing.Term.chain p n) =
      (Finset.range (n+1)).sup' (by simp) (fun i => (p i).play U f) :=
  Pairing.Term.read_chain ..

variable {p q : Sheet ι α} {B : ℝ}

private lemma marks_raise (h : p.Marks B) {t : ι → ℝ} {D : ℝ}
    (l : ∀ i, |t i| ≤ D) :
    (raise p t).Marks (B + D) := by
  unfold Sheet.Marks raise
  rw [Pairing.Term.all_map]
  apply Pairing.Term.All.imp h
  intro a s b i
  change |a.2 i + t i| + |s| ≤ _
  linarith only [b i, abs_add_le (a.2 i) (t i), l i]

private lemma play_raise (h : p.Marks B) {t : ι → ℝ} {s : ℝ}
    (l : Tendsto t U (𝓝 s)) :
    (raise p t).play U f = shift (p.play U f) s := by
  unfold raise Sheet.play Pairing.Term.read
  rw [Pairing.Term.interp_map]
  symm
  apply Pairing.Term.map_interp (shift · s) (fun _ _ => shift_inf ..) (fun _ _ => shift_sup ..)
  · intro x y
    simp only [shift_shift, add_comm x s]
  rintro ⟨a,u⟩ hu
  change shift (shift (f a) (limUnder U u)) s = shift (f a) (limUnder U (fun i => u i + t i))
  obtain ⟨r,b⟩ := Pairing.Term.All.mem h hu
  have bu : ∀ᶠ i in U, |u i| ≤ B :=
    .of_forall fun i => (le_add_of_nonneg_right (abs_nonneg r)).trans (b i)
  rw [((tendsto_score bu).add l).limUnder_eq, shift_shift]

private lemma size_meshStep (n : ℕ) (δ : ℝ) (p q : Sheet ι α) (u : ι → I) :
    (mosaic n δ p q u).size = (2*n+1) * (p.size + q.size) :=
  size_chain (fun _ => by simp [raise]) _

public lemma slot_marks {n j : ℕ} {δ : ℝ} (hj : j ≤ 2*n) (hd : 0 ≤ δ)
    (t : I) :
    |(t:ℝ) * (((j:ℝ)-n)*δ)| ≤ n*δ ∧
    |((t:ℝ)-1) * (((j:ℝ)-n)*δ)| ≤ n*δ := by
  have aux (x : ℝ) (lx : -1 ≤ x) (hx : x ≤ 1) : |x * (((j:ℝ)-n)*δ)| ≤ n*δ := by
    rw [abs_mul, abs_mul, abs_of_nonneg hd]
    refine (mul_le_of_le_one_left (by positivity) (abs_le.mpr ⟨lx, hx⟩)).trans ?_
    have : (j:ℝ) ≤ 2*n := by exact_mod_cast hj
    gcongr
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨lo,hi⟩ := t.property
  constructor <;> apply aux <;> linarith

private lemma marks_meshStep (hp : p.Marks B) (hq : q.Marks B) (n : ℕ) {δ : ℝ} (hd : 0 ≤ δ)
    (u : ι → I) :
    (mosaic n δ p q u).Marks (B + n*δ) := by
  apply all_chain
  intro j hj
  exact ⟨marks_raise hp fun i => (slot_marks hj hd (u i)).1,
    marks_raise hq fun i => (slot_marks hj hd (u i)).2⟩

public lemma play_meshStep {D : ℝ} (hp : p.Marks B) (hq : q.Marks D) (n : ℕ) (δ : ℝ) (u : ι → I) :
    (mosaic n δ p q u).play U f =
      mesh n δ (p.play U f) (q.play U f) (limUnder U u) := by
  have tu : Tendsto u U (𝓝 (limUnder U u)) := (U.map u).le_nhds_lim
  have t : Tendsto (fun i => (u i:ℝ)) U (𝓝 ((limUnder U u : I):ℝ)) :=
    (continuous_subtype_val.tendsto _).comp tu
  rw [mosaic, play_chain, mesh]
  congr 1
  funext j
  exact congrArg₂ (· ⊓ ·)
    (play_raise U f hp (t.mul_const _))
    (play_raise U f hq ((t.sub_const 1).mul_const _))

/-! ### Compile -/

private lemma size_guard (o : α) (w : ℝ) (p : Sheet ι α) :
    (p.guard (o,0) w).size = p.size + 2 := rfl

private lemma marks_guard (o : α) {w : ℝ} (hw : 0 ≤ w) (b : w ≤ B)
    (p : Sheet ι α) (h : p.Marks B) :
    Sheet.Marks B (p.guard (o,0) w) := by
  refine ⟨⟨h, fun i => ?_⟩, fun i => ?_⟩ <;>
    simp [abs_of_nonneg hw, b]

variable (o : α) (w : ℝ) (n : ℕ) (δ : ℝ)

private lemma size_clippedMesh (x : Rope ι α) :
    (clippedMesh o w n δ x).size ≤ 3 * ((2*n+1)*2+2) ^ x.depth := by
  induction x with
  | leaf => simp [clippedMesh, size_guard]
  | seg _ x y i j =>
    rw [clippedMesh, size_guard, size_meshStep, Rope.depth, pow_succ]
    let c := 3 * ((2*n+1)*2+2) ^ max x.depth y.depth
    have hc : 0 < c := by unfold c; positivity
    calc
      _ ≤ (2*n+1)*(c+c) + 2*c :=
        Nat.add_le_add (Nat.mul_le_mul_left _
          (Nat.add_le_add (i.trans (by unfold c; gcongr; omega))
            (j.trans (by unfold c; gcongr; omega))))
          (by omega)
      _ = _ := by unfold c; ring

private lemma use_clippedMesh (x : Rope ι α) {P : α → Prop}
    (ho : P o) (h : x.All P) :
    (clippedMesh o w n δ x).All fun a _ => P a.1 := by
  induction x with
  | leaf => exact ⟨⟨h,ho⟩,ho⟩
  | seg _ _ _ i j =>
    refine ⟨⟨all_chain ?_, ho⟩,ho⟩
    intro a _
    rw [Pairing.Term.All]
    unfold raise
    rw [Pairing.Term.all_map, Pairing.Term.all_map]
    exact ⟨i h.1, j h.2⟩

variable {w δ}

public lemma guard_clippedMesh (hw : 0 ≤ w) (x : Rope ι α) :
    (clippedMesh o w n δ x).Sealed (o,0) w := by
  cases x <;> exact Pairing.Term.sealed_guard hw

public lemma marks_clippedMesh (hw : 0 ≤ w) (hd : 0 ≤ δ) (x : Rope ι α) :
    (clippedMesh o w n δ x).Marks (w + x.depth * (n*δ)) := by
  induction x with
  | leaf =>
    rw [clippedMesh]
    simp only [Rope.depth, Nat.cast_zero, zero_mul, add_zero]
    exact marks_guard _ hw le_rfl _ (fun i => by simp [hw])
  | seg u x y i j =>
    rw [clippedMesh]
    apply marks_guard _ hw (le_add_of_nonneg_right (by positivity))
    rw [Rope.depth, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
    exact marks_meshStep (i.mono (by gcongr; exact le_max_left ..))
      (j.mono (by gcongr; exact le_max_right ..)) n hd u

variable [MetricSpace W] [Priced W] [Space W]

private lemma mesh_err (hd : 0 ≤ δ) (hn : w+w ≤ n*δ) {a b c a' b' : W}
    (ha : Strip a c w) (hb : Strip b c w)
    {d : ℝ} (ea : dist a a' ≤ d) (eb : dist b b' ≤ d) (t : I) :
    dist (clip (mesh n δ a b t) c w) (chord a' b' t) ≤ d + δ := by
  rw [add_comm d]
  refine (dist_triangle _ (chord a b t) _).trans (add_le_add ?_ ((dist_chord_le ..).trans ?_))
  · have s := ha.chord hb t
    rw [chord_same, show (1-(t:ℝ))*w+(t:ℝ)*w=w by ring] at s
    refine le_trans ?_ (strip_mesh hd ((ha.trans hb.symm).mono hn) t).dist_le
    simpa [s.clip_eq] using dist_clip_le (mesh n δ a b t) c (chord a b t) c w w
  · have hp := t.2.1
    have hp' := sub_nonneg.mpr t.2.2
    linear_combination (1 - (t:ℝ)) * ea + (t:ℝ) * eb

public lemma error_clippedMesh (hw : 0 ≤ w) (hd : 0 ≤ δ) (hn : w+w ≤ n*δ)
    (x : Rope ι α) (h : x.All fun a => dist (f a) (clip (f a) (f o) w) ≤ δ) :
    dist ((clippedMesh o w n δ x).play U f) (x.read U f) ≤ δ + x.depth * δ := by
  induction x with
  | leaf a =>
    have : limUnder U (0 : ι → ℝ) = 0 := tendsto_const_nhds.limUnder_eq
    rw [clippedMesh, Sheet.play_guard, Sheet.play_leaf, this, add_zero, shift_zero, dist_comm,
        Rope.depth, Nat.cast_zero, zero_mul, add_zero]
    exact h
  | seg u x y i j =>
    rw [clippedMesh, Sheet.play_guard, play_meshStep U f (marks_clippedMesh o n hw hd x) (marks_clippedMesh o n hw hd y),
        Rope.depth, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, Rope.read]
    apply mesh_err n hd hn
    · exact Sheet.strip_play _ _ _ (guard_clippedMesh o n hw x)
    · exact Sheet.strip_play _ _ _ (guard_clippedMesh o n hw y)
    · exact (i h.1).trans (by gcongr; exact le_max_left ..)
    · exact (j h.2).trans (by gcongr; exact le_max_right ..)

end Stencil

attribute [local instance] clipTail

universe u v

namespace Stencil

/-- Guarantees for baking up to depth D, error ε. -/
public structure Guarantees (D : ℕ) (N ε : ℝ) (M w : ℕ)
    (r : MeshScale ε w) : Prop where
  pos : 1 ≤ w
  le : w ≤ M
  clip {R : ℝ} (hR : 0 < R) {W : Type v} [Lattice W] [Book W]
    [MetricSpace W] [Priced W] [Space W] {a b : W} :
    Rapid a b (N*R) 0 → dist a (ShiftedLattice.clip a b (w*R)) ≤ r.pitch*R
  compiles {ι : Type} {α : Type u} {R : ℝ} (hR : 0 < R) (o : α)
    (x : Rope ι α) (h : x.depth ≤ D) :
    let p := clippedMesh o (w*R) r.n (r.pitch*R) x
    p.size ≤ M ∧ p.Marks (M*R) ∧ p.Sealed (o,0) (w*R) ∧
    (∀ P : α → Prop, P o → x.All P → p.All fun a _ => P a.1) ∧
    ∀ (U : Ultrafilter ι) {W : Type v} [Lattice W] [Book W]
      [MetricSpace W] [Priced W] [Space W] (f : α → W),
      x.All (fun a => Rapid (f a) (f o) (N*R) 0) →
      dist (p.play U f) (x.read U f) ≤ ε*R

public theorem available (D : ℕ) {N ε : ℝ} (hn : 0 ≤ N) (he : 0 < ε) :
    ∃ M w : ℕ, ∃ r : MeshScale ε w, Guarantees.{u,v} D N ε M w r := by
  obtain ⟨j,jpos,jle⟩ : ∃ j : ℕ, (0:ℝ) < j ∧ (D+1)/ε ≤ (j:ℝ) :=
    let ⟨j,h⟩ := exists_nat_ge (((D:ℝ)+1)/ε)
    ⟨j, lt_of_lt_of_le (by positivity) h, h⟩
  let d := 1 / (j:ℝ)
  have hd : 0 < d := one_div_pos.mpr jpos
  have hd' : ((D:ℝ)+1)*d ≤ ε := by
    rwa [show d = 1/(j:ℝ) from rfl, ← mul_div_assoc, mul_one, div_le_iff₀ jpos,
      mul_comm ε, ← div_le_iff₀ he]
  have dle : d ≤ ε := le_trans (le_mul_of_one_le_left hd.le
    (le_add_of_nonneg_left (by positivity))) hd'
  obtain ⟨w, hw⟩ := exists_nat_ge (toll N d)
  let n := (w+w)*j
  have hn' : (n:ℝ)*d = (w:ℝ)+w := by
    unfold n d
    rw [Nat.cast_mul, Nat.cast_add, mul_assoc, mul_one_div_cancel jpos.ne', mul_one]
  obtain ⟨m, hm⟩ := exists_nat_ge ((w:ℝ) + D * (n*d))
  let s := 3 * ((2*n+1)*2+2) ^ D
  let M := w + m + s
  refine ⟨M, w, ⟨n,d,hd,dle,hn'⟩,
    by exact_mod_cast (toll_one hn hd).trans hw, by unfold M; omega, ?_, ?_⟩
  · intro R hR W _ _ _ _ _ a b h
    rw [← tail_fee _ _ (by positivity)]
    exact toll_bound hn hd hR h (by gcongr)
  intro ι α R hR o x hx
  have w0 : 0 ≤ (w:ℝ)*R := by positivity
  have d0 : 0 ≤ d*R := by positivity
  refine ⟨?_, (marks_clippedMesh o n w0 d0 x).mono ?_,
    guard_clippedMesh o n w0 x, fun P => use_clippedMesh o _ _ _ x, ?_⟩
  · refine (size_clippedMesh ..).trans (le_trans (b := s) ?_ (by unfold M; omega))
    unfold s
    gcongr
  · rw [← mul_assoc (n:ℝ), ← mul_assoc, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ hR.le
    exact le_trans (by gcongr) (hm.trans (by exact_mod_cast (by unfold M; omega : m ≤ M)))
  intro U W _ _ _ _ _ f hf
  refine (error_clippedMesh U f o n w0 d0 (by linear_combination - R * hn') x (hf.imp ?_)).trans ?_
  · intro a ha
    rw [← tail_fee _ _ w0]
    exact toll_bound hn hd hR ha (by gcongr)
  · calc
      _ ≤ d*R + D*(d*R) := by gcongr
      _ ≤ ε*R := by linear_combination R * hd'

end Stencil

open Stencil in
/-- Uniform geodesic-to-lattice approximation. Through the cloud, compile any rope
into a sheet with bounded scores and a final seal, no new labels except the
reference. Accuracy holds for any realization with the given budget on leaves. -/
public theorem stencil (D : ℕ) {N ε : ℝ} (hn : 0 ≤ N) (he : 0 < ε) :
    ∃ M w : ℕ, 1 ≤ w ∧ w ≤ M ∧
      ∀ {ι : Type} {α : Type u} {R : ℝ}, 0 < R → ∀ (o : α) (x : Rope ι α),
        x.depth ≤ D → ∃ p : Sheet ι α,
          p.size ≤ M ∧ p.Marks (M*R) ∧ p.Sealed (o,0) (w*R) ∧
          (∀ P : α → Prop, P o → x.All P → p.All fun a _ => P a.1) ∧
          ∀ (U : Ultrafilter ι) {W : Type v} [Lattice W] [Book W]
            [MetricSpace W] [Priced W] [Space W] (f : α → W),
            x.All (fun a => Rapid (f a) (f o) (N*R) 0) →
            dist (p.play U f) (x.read U f) ≤ ε*R := by
  obtain ⟨M,w,r,h⟩ := available.{u,v} D hn he
  refine ⟨M,w,h.pos,h.le,?_⟩
  intro _ _ _ hR o x depth
  exact ⟨_,h.compiles hR o x depth⟩

end OAI.NumberTheory.Transcendence.VolumeComparison
