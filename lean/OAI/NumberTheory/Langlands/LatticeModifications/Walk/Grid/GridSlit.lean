module

public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.Slit
public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid.GridGates
public import OAI.NumberTheory.Langlands.WalkNFlag
public import OAI.NumberTheory.Langlands.AbelEnd
public import OAI.NumberTheory.Langlands.LengthRanked
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Gates with local intertwining, and grading

Ingredients for PointerGrid.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid
open Heat

variable {C : Ac} [Abel C] {X : C}

lemma eval_comm {f g : Mor X X} (h : Commute f g) (x : El X) :
    f (g x) = g (f x) := by rw [← Mor.mul_apply, h.eq, Mor.mul_apply]

section
variable (S : IsoA X X) {U V : Sb X} {g : Mor X X}

lemma mem_up (x : El X) :
    x ∈ (ord S.sub).up U ↔ ∃ y ∈ U, ∃ z ∈ U, y + S.hom z = x := by
  change x ∈ U ⊔ S.hom.push U ↔ _
  constructor
  · rintro ⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨y,hy,z,hz,rfl⟩
  · rintro ⟨y,hy,z,hz,rfl⟩
    exact ⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩

lemma mem_down (x : El X) :
    x ∈ (ord S.sub).down U ↔ x ∈ U ∧ S.hom x ∈ U :=
  Iff.rfl

lemma sends_up (h : g.Sends U V) (k : ∀ x ∈ U, g (S.hom x) = S.hom (g x)) :
    g.Sends ((ord S.sub).up U) ((ord S.sub).up V) := by
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := (mem_up S x).mp hx
  rw [Mor.map_add, k z hz, mem_up]
  exact ⟨_,h hy,_,h hz,rfl⟩

lemma sends_down (h : g.Sends U V) (k : ∀ x ∈ U, g (S.hom x) = S.hom (g x)) :
    g.Sends ((ord S.sub).down U) ((ord S.sub).down V) := by
  intro x hx
  obtain ⟨hx,hS⟩ := (mem_down S x).mp hx
  rw [mem_down, ← k x hx]
  exact ⟨h hx,h hS⟩

lemma stable_sends (k : Commute g S.hom) :
    (ord S.sub).Stable (ord S.sub) g.Sends :=
  ⟨fun h => sends_up _ h (fun x _ => eval_comm k x),
    fun h => sends_down _ h (fun x _ => eval_comm k x)⟩

end

section
variable {p : Mor X X} (hp : p*p=p)
include hp

lemma mem_proj {x : El X} : x ∈ p.range ↔ p x = x := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [← Mor.mul_apply, hp]
  · exact fun h => ⟨x,h⟩

omit hp in
def gradeOne (p : Mor X X) (U : Sb X) : Sb X :=
  p.push U ⊔ U ⊓ p.ker

omit hp in
lemma gradeOne_sends {g : Mor X X} (hg : Commute g p)
    {U V : Sb X} (h : g.Sends U V) : g.Sends (gradeOne p U) (gradeOne p V) := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,y,⟨hy,hk⟩,rfl⟩
  change p y = 0 at hk
  rw [Mor.map_add, eval_comm hg x]
  refine ⟨_,⟨_,h hx,rfl⟩,_,⟨h hy,?_⟩,rfl⟩
  rw [Mor.mem_ker, ← eval_comm hg, hk, Mor.map_zero]

lemma gradeOne_inv (U : Sb X) : p.Sends (gradeOne p U) (gradeOne p U) := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,y,⟨_,hk⟩,rfl⟩
  change p y = 0 at hk
  rw [Mor.map_add, hk, add_zero, ← Mor.mul_apply, hp]
  exact (show p.push U ≤ gradeOne p U from le_sup_left) ⟨x,hx,rfl⟩

lemma gradeOne_fix {U : Sb X} (h : p.Sends U U) : gradeOne p U = U := by
  apply le_antisymm (sup_le (Mor.sends_iff_push.mp h) inf_le_left)
  intro x hx
  refine ⟨_,⟨x,hx,rfl⟩,x - p x,⟨U.sub_mem hx (h hx),?_⟩,by simp⟩
  rw [Mor.mem_ker, Mor.map_sub, ← Mor.mul_apply, hp, sub_self]

lemma gradeOne_rank [Measured C] (U : Sb X) : rk (gradeOne p U) = rk U := by
  have e : p.push U ⊓ (U ⊓ p.ker) = ⊥ := by
    apply bot_unique
    rintro x ⟨hx,_,hk⟩
    exact ((mem_proj hp).mp (p.push_le_range U hx)).symm.trans hk
  have h := (len C).modular (p.push U) (U ⊓ p.ker)
  rw [e, Length.sb_bot, add_zero, Length.sb_push_add] at h
  exact h

def gradeMap (hp : p*p=p) : BoundedOrderHom (Sb X) (Sb X) where
  toFun := gradeOne p
  monotone' := fun _ _ h => sup_le_sup (p.push_mono h) (inf_le_inf h le_rfl)
  map_top' := gradeOne_fix hp (fun _ _ => trivial)
  map_bot' := by simp [gradeOne]

end

variable [Measured C] {ι : Type*} (P : ι → Mor X X)

structure Grading where
  map : BoundedOrderHom (Sb X) (Sb X)
  rank (U : Sb X) : rk (map U) = rk U
  sends {g : Mor X X} : (∀ i, Commute g (P i)) →
    ∀ {U V}, g.Sends U V → g.Sends (map U) (map V)
  stable (i : ι) (U : Sb X) : (P i).Sends (map U) (map U)
  fixes {U : Sb X} : (∀ i, (P i).Sends U U) → map U = U

lemma grading_exists [Finite ι] (hp : ∀ i, P i * P i = P i) (hc : ∀ i j, Commute (P i) (P j)) :
    Nonempty (Grading P) := by
  classical
  let := Fintype.ofFinite ι
  have aux (s : Finset ι) : ∃ map : BoundedOrderHom (Sb X) (Sb X),
      (∀ U, rk (map U) = rk U) ∧
      (∀ g : Mor X X, (∀ i, Commute g (P i)) → ∀ U V, g.Sends U V → g.Sends (map U) (map V)) ∧
      (∀ i ∈ s, ∀ U, (P i).Sends (map U) (map U)) ∧
      (∀ U, (∀ i, (P i).Sends U U) → map U = U) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨.id _, fun _ => rfl, fun _ _ _ _ h => h, by simp, fun _ _ => rfl⟩
    | @insert i s _ ih =>
      obtain ⟨f,hr,hg,hs,hf⟩ := ih
      refine ⟨(gradeMap (hp i)).comp f, fun U => (gradeOne_rank (hp i) _).trans (hr U),
        fun g h U V e => gradeOne_sends (h i) (hg g h U V e), ?_, ?_⟩
      · intro j hj U
        rcases Finset.mem_insert.mp hj with rfl | k
        · exact gradeOne_inv (hp _) _
        exact gradeOne_sends (hc j i) (hs j k U)
      · intro U h
        change gradeOne _ (f U) = _
        rw [hf U h, gradeOne_fix (hp i) (h i)]
  obtain ⟨f,hr,hg,hs,hf⟩ := aux .univ
  exact ⟨⟨f,hr,fun h _ _ => hg _ h _ _,fun i => hs i (Finset.mem_univ _),fun h => hf _ h⟩⟩

omit [Measured C] in
lemma power_sends (S : IsoA X X) (U : Sb X) {k t : ℕ} (hk : k ≤ t) :
    (S.hom ^ k).Sends U ((ord S.sub).up^[t] U) := by
  have eq : (S.hom ^ k).push U = S.sub^[k] U := by
    clear hk
    induction k with
    | zero => simp [Mor.one_def]
    | succ k ih =>
      rw [pow_succ', Mor.mul_def, Mor.seq_push, ih, Function.iterate_succ_apply']
      rfl
  rw [Mor.sends_iff_push, eq]
  exact pow_le_ord _ hk _

omit [Measured C] in
lemma sum_sends {U V : Sb X} (s : Finset ι) (h : ∀ i, (P i).Sends U V) :
    (∑ i ∈ s, P i).Sends U V := by
  classical
  induction s using Finset.induction_on with
  | empty => intro x _; rw [Finset.sum_empty, Mor.zero_apply]; exact V.zero_mem
  | @insert i s hi ih =>
    intro x hx
    rw [Finset.sum_insert hi, Mor.add_apply]
    exact V.add_mem (h i hx) (ih hx)

/-- Blockwise polynomial interpolation of σ. -/
lemma grade_interp [Fintype ι] (G : Grading P) (S σ : IsoA X X)
    {Λ : Type*} (c : Λ → Mor X X) {t : ℕ}
    (hs : ∀ i, Commute S.hom (P i))
    (hp : ∑ i, P i = 1)
    (hc : ∀ a i, Commute (c a) (P i))
    (hint : ∀ i, ∃ f : Fin t → Λ, P i * σ.hom =
      P i * ∑ j : Fin t, S.hom ^ j.val * c (f j))
    (U : Sb X) (h : ∀ a, (c a).Sends U U) :
    σ.sub (G.map U) ≤ G.map ((ord S.sub).up^[t] U) := by
  let V := (ord S.sub).up^[t] U
  change σ.hom.push _ ≤ G.map V
  rw [← Mor.sends_iff_push]
  have e : σ.hom = ∑ i, P i * σ.hom := by rw [← Finset.sum_mul, hp, one_mul]
  rw [e]
  apply sum_sends
  intro i
  obtain ⟨f,hf⟩ := hint i
  rw [hf]
  apply Mor.Sends.seq _ (G.stable i V)
  apply sum_sends
  intro j
  apply Mor.Sends.seq (G.sends (hc _) (h _))
  exact G.sends (fun i => (hs i).pow_left _) (power_sends _ _ j.isLt.le)

end OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid
end
end

/-!
# Polynomial degree rail

A truncated degree presentation for ordinary heat, giving the slit
and the propagation of costs to restored flags.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid
open Heat

variable {C : Ac} {X : C}

structure Rail (Λ : Type*) [Semiring Λ] (S : IsoA X X) (d : ℕ) where
  deg : Matrix (Fin d) (Fin d) Λ →+* Mor X X
  step (i : ℕ) : i < d →
    S.hom * deg (low Λ d i) = deg (raiseDeg Λ d 1) * deg (low Λ d i)

namespace Rail

variable {Λ : Type*} [Semiring Λ] {S : IsoA X X} {d : ℕ} (A : Rail Λ S d)

def proj (i : ℕ) := A.deg (low Λ d i)
def drop (i : ℕ) := A.deg (dropDeg Λ d i)
def raise (i : ℕ) := A.deg (raiseDeg Λ d i)

variable [Abel C]

def band (i : ℕ) := (A.proj i).range

def Constant (T : Sb X) : Prop := ∀ M, (A.deg M).Sends T T

lemma constant_top : A.Constant ⊤ := fun _ _ _ => trivial

variable {i j : ℕ} {x : El X}

lemma mem_band : x ∈ A.band i ↔ A.proj i x = x := by
  apply mem_proj
  rw [proj, ← map_mul, low_id _ _ le_rfl]

lemma proj_mem (x : El X) : A.proj i x ∈ A.band i := ⟨x,rfl⟩

lemma band_zero : A.band 0 = ⊥ := by simp [band, proj, low_zero]

lemma band_top : A.band d = ⊤ := by
  ext x
  simp [mem_band, proj, low_top]

lemma band_mono (h : i ≤ j) : A.band i ≤ A.band j := by
  rintro _ ⟨x,rfl⟩
  rw [mem_band, ← Mor.mul_apply, proj, proj, ← map_mul, low_id _ _ h]

lemma drop_mem (i) (hx : x ∈ A.band j) : A.drop i x ∈ A.band (j-i) := by
  rcases hx with ⟨x,rfl⟩
  rw [mem_band, ← Mor.mul_apply (A.drop i), ← Mor.mul_apply]
  unfold proj drop
  rw [← map_mul _ (dropDeg Λ d i), ← map_mul, low_drop]

lemma raise_mem (i) (hx : x ∈ A.band j) : A.raise i x ∈ A.band (j+i) := by
  rcases hx with ⟨x,rfl⟩
  rw [mem_band, ← Mor.mul_apply (A.raise i), ← Mor.mul_apply]
  unfold proj raise
  rw [← map_mul _ (raiseDeg Λ d i), ← map_mul, low_raise]

lemma drop_raise_eq (h : j ≤ d-i) (hx : x ∈ A.band j) :
    A.drop i (A.raise i x) = x := by
  rw [← Mor.mul_apply, drop, raise, ← map_mul, drop_raise]
  exact A.mem_band.mp (A.band_mono h hx)

lemma decomp (i) (x : El X) : A.proj i x + A.raise i (A.drop i x) = x := by
  rw [← Mor.mul_apply, ← Mor.add_apply, proj, raise, drop, ← map_mul, ← map_add,
    low_add_raise_drop, map_one, Mor.one_apply]

lemma step_eq (h : i < d) (hx : x ∈ A.band i) : S.hom x = A.raise 1 x := by
  obtain ⟨x,rfl⟩ := hx
  rw [← Mor.mul_apply, proj, A.step i h, Mor.mul_apply]
  rfl

variable {T : Sb X}

lemma step_mem (ht : A.Constant T) (h : i < d) (hx : x ∈ T ⊓ A.band i) :
    S.hom x ∈ T ⊓ A.band (i+1) := by
  rw [A.step_eq h hx.2]
  exact ⟨ht _ hx.1, A.raise_mem _ hx.2⟩

lemma up_eq (ht : A.Constant T) (hl : 0 < i) (hr : i < d) :
    (ord S.sub).up (T ⊓ A.band i) = T ⊓ A.band (i+1) := by
  ext x
  rw [mem_up]
  constructor
  · rintro ⟨y,hy,z,hz,rfl⟩
    exact Sb.add_mem _ ⟨hy.1,A.band_mono (by omega) hy.2⟩ (A.step_mem ht hr hz)
  · rintro ⟨xt,xb⟩
    have b : A.drop 1 x ∈ A.band i := by simpa using A.drop_mem 1 xb
    refine ⟨A.proj 1 x, ⟨ht _ xt,A.band_mono hl (A.proj_mem _)⟩,
      A.drop 1 x, ⟨ht _ xt,b⟩, ?_⟩
    rw [A.step_eq hr b, A.decomp]

lemma down_eq (ht : A.Constant T) (hl : 0 < i) (hr : i < d) :
    (ord S.sub).down (T ⊓ A.band i) = T ⊓ A.band (i-1) := by
  ext x
  rw [mem_down]
  constructor
  · rintro ⟨⟨xt,xb⟩,_,sx⟩
    rw [A.step_eq hr xb] at sx
    have m := A.drop_mem 1 sx
    rw [A.drop_raise_eq (by omega) xb] at m
    exact ⟨xt,m⟩
  · intro m
    refine ⟨⟨m.1,A.band_mono (by omega) m.2⟩,?_⟩
    simpa [Nat.sub_add_cancel hl] using A.step_mem ht (by omega) m

variable {h : ℕ} (hd : d = 2*h) {w : Node}
include hd

lemma run_eq (ht : A.Constant T) (hw : Stage h w) :
    (ord S.sub).run w (T ⊓ A.band h) = T ⊓ A.band (level h w) :=
  (ord S.sub).stage_run (fun i => T ⊓ A.band i)
    (fun _ l r => A.up_eq ht l (by omega))
    (fun _ l r => A.down_eq ht l (by omega)) hw

lemma fail (hw : Fail h w) : (ord S.sub).run w (A.band h) = ⊥ := by
  simpa [hw.level_eq, A.band_zero] using A.run_eq hd A.constant_top hw.stage

lemma win (ht : A.Constant T) (hw : Win h w) :
    (ord S.sub).run w (T ⊓ A.band h) = T := by
  rw [A.run_eq hd ht hw.stage, hw.level_eq, ← hd, A.band_top, inf_top_eq]

lemma win_top (hw : Win h w) : (ord S.sub).run w (A.band h) = ⊤ := by
  simpa using A.win hd A.constant_top hw

lemma drop_range : (A.drop h).range = A.band h := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    have e := A.drop_mem h (show y ∈ A.band d by rw [A.band_top]; trivial)
    rwa [show d-h=h by omega] at e
  · intro m
    exact ⟨_, A.drop_raise_eq (by omega) m⟩

omit hd in
lemma drop_ker (i : ℕ) : (A.drop i).ker = A.band i := by
  ext x
  rw [Mor.mem_ker]
  constructor
  · intro e
    exact A.mem_band.mpr (by simpa [e] using A.decomp i x)
  · intro m
    simpa [A.band_zero] using A.drop_mem i m

lemma half [Measured C] : 2 * rk (A.band h) = rk (⊤ : Sb X) := by
  have e := (len C).sb_push_add (A.drop h) ⊤
  rw [Mor.push_top, top_inf_eq, A.drop_range hd, A.drop_ker] at e
  rw [two_mul]
  exact e

lemma half_cut [Measured C] {U V : Sb X}
    (h₁ : U ≤ V) (h₂ : (A.drop h).Sends U V) :
    rk U ≤ 2 * rk (V ⊓ A.band h) := by
  rw [Sb.rk_eq, ← (len C).sb_push_add (A.drop h) U, two_mul, A.drop_ker]
  have r := (A.drop h).push_le_range U
  rw [A.drop_range hd] at r
  exact add_le_add
    (rk_mono (le_inf (Mor.sends_iff_push.mp h₂) r))
    (rk_mono (inf_le_inf h₁ le_rfl))

omit hd in
lemma gate_band {g : Mor X X} (hg : ∀ M, Commute g (A.deg M))
    (hx : x ∈ A.band i) : g x ∈ A.band i := by
  rcases hx with ⟨x,rfl⟩
  rw [proj, eval_comm (hg _)]
  exact A.proj_mem _

lemma sends {g : Mor X X} (hg : ∀ M, Commute g (A.deg M))
    {U V : Sb X} (hu : g.Sends U V) (hw : Stage h w) :
    g.Sends ((ord S.sub).run w (U ⊓ A.band h)) ((ord S.sub).run w (V ⊓ A.band h)) := by
  have sq (j : ℕ) (r : j < 2*h) (B : Sb X) (hb : B ≤ A.band j) :
      ∀ x ∈ B, g (S.hom x) = S.hom (g x) := by
    intro x hx
    have m := hb hx
    rw [A.step_eq (by omega) m, A.step_eq (by omega) (A.gate_band hg m)]
    exact eval_comm (hg _) _
  let P (j) (f : Sb X → Sb X) :=
    f (U ⊓ A.band h) ≤ A.band j ∧ g.Sends (f (U ⊓ A.band h)) (f (V ⊓ A.band h))
  refine ((ord S.sub).stage_induction P ?_ ?_ ?_ hw).2
  · exact ⟨inf_le_right, fun _ hx => ⟨hu hx.1, A.gate_band hg hx.2⟩⟩
  · rintro j l r f ⟨b,s⟩
    refine ⟨le_trans ((ord S.sub).up_mono b) ?_, sends_up S s (sq j r _ b)⟩
    simpa using (A.up_eq A.constant_top l (by omega)).le
  · rintro j l r f ⟨b,s⟩
    refine ⟨le_trans ((ord S.sub).down_mono b) ?_, sends_down S s (sq j r _ b)⟩
    simpa using (A.down_eq A.constant_top l (by omega)).le

end Rail
end OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid
end
end

/-! # The slit criterion from gates and sign motions -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid
open Heat NFlag

variable {C : Ac} [Abel C] [Measured C] {X : C}

lemma rank_sub (S : IsoA X X) (U : Sb X) : usualRank (S.sub U) = usualRank U :=
  (len C).sb_push_monic S.hom_monic U

variable {Λ : Type*} [Semiring Λ] {S : IsoA X X}
  {h d : ℕ} (A : Rail Λ S d) (hd : d = 2*h)
  {ι : Type*} [Fintype ι] (P : ι → Mor X X)
  (c : Λ → Mor X X)

include hd in
lemma Rail.slit {n a B t : ℕ} {F Z : NFlag n (Sb X)}
    (pid : ∀ i, P i * P i = P i)
    (pcs : ∀ i j, Commute (P i) (P j))
    (sum : ∑ i, P i = 1)
    (sp : ∀ i, Commute S.hom (P i))
    (cp : ∀ r i, Commute (c r) (P i))
    (cs : ∀ r, Commute (c r) S.hom)
    (inv : ∀ r, Loss (c r) F F 0)
    (dropLoss : Loss (A.drop h) F F a)
    (fwd : Loss (aid X) F Z B)
    (bwd : Loss (aid X) Z F B)
    (zp : ∀ k i, (P i).Sends (Z.ge k) (Z.ge k))
    (zc : ∀ k, A.Constant (Z.ge k))
    (motion : ∀ H : NFlag n (Sb X), Loss (aid X) H Z B → Loss (aid X) Z H B →
      (∀ g : Mor X X, (∀ i, Commute g (P i)) → (∀ M, Commute g (A.deg M)) →
        ∀ k, Loss g F F k → Loss g H H k) →
      ∃ σ : IsoA X X, 2 * (a+100:ℝ) * len C X ≤ H.d1 (H.along σ) ∧
        ∀ i, ∃ f : Fin t → Λ, P i * σ.hom =
          P i * ∑ j : Fin t, S.hom ^ j.val * c (f j)) :
    SlitAt S.sub usualRank F.state h t (A.band h) (a:ℤ) := by
  refine ⟨A.half hd, fun i => ?_, fun _ hw => A.fail hd hw,
    fun _ hw => A.win_top hd hw, ?_⟩
  · exact A.half_cut hd (F.state.mono (by omega)) (loss_iff_state.mp dropLoss i)
  intro w hw
  obtain ⟨G⟩ := grading_exists P pid pcs
  let f (U : Sb X) := G.map ((ord S.sub).run w (U ⊓ A.band h))
  have fm : Monotone f :=
    fun _ _ h => G.map.monotone ((ord S.sub).run_mono w (inf_le_inf h le_rfl))
  have ft : f ⊤ = ⊤ := by unfold f; rw [top_inf_eq, A.win_top hd hw, map_top]
  have fb : f ⊥ = ⊥ := by unfold f; rw [bot_inf_eq, run_bot, map_bot]
  have fz (k) : f (Z.ge k) = Z.ge k := by
    unfold f
    rw [A.win hd (zc k) hw, G.fixes (zp k)]
  let H := F.map f fm ft fb
  have fw : Loss (aid X) H Z B := by
    intro i
    rw [Mor.sends_aid_iff, ← fz]
    exact fm (Mor.sends_aid_iff.mp (fwd i))
  have bw : Loss (aid X) Z H B := by
    intro i
    rw [Mor.sends_aid_iff, ← fz]
    exact fm (Mor.sends_aid_iff.mp (bwd i))
  obtain ⟨σ,big,hint⟩ := motion H fw bw fun _ gp gd _ loss i =>
    G.sends gp (A.sends hd gd (loss i) hw.stage)
  apply displaced_of_grading (rank_sub S) usualRank G.map G.rank σ.sub (rank_sub σ)
  · rw [← d1_state, state_along] at big
    rw [show usualRank (⊤ : Sb X) = _ from Sb.rk_top X]
    push_cast
    exact big
  · intro u i
    exact grade_interp P G S σ c sp sum cp hint _ fun r =>
      (stable_sends S (cs r)).run u (show (c r).Sends (F.state i) _ by
        simpa using loss_iff_state.mp (inv r) i)

end OAI.NumberTheory.Langlands.LatticeModifications.Walk.Grid
