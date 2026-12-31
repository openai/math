module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Film
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Rank tests on visible arrows at assembly

Order (or convex hull) comparisons at raw component level applied to finite
lists of scores propagate to rank tests of visible arrows. We only need
finite-length source/target here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat

open Filter
open scoped Ac Topology ENNReal

section

variable {b : Bench} {G : Type} [AddCommGroup G] {R : Graded b.N G}
variable {H D : Heart} (e : b.Eye H)
variable {c : Coat R} (d : c.Ink b.A)

/-- Single score at the raw level. -/
structure Score where
  {X Y : b.N}
  src : Sb (e.eval X)
  tgt : Sb (e.eval Y)
  a : b.Arr X Y
  ok : d.ok a

variable {e d}

def Score.weight (x : Score e d) (v : Film e d.toMedium D) : ℝ :=
  gap ((v.sp x.a).push (v.wash _ x.src)) (v.wash _ x.tgt)

end

variable {I : Type} {U : UFrame I}
variable {b : I → Bench} {H D : I → Heart}
variable {e : ∀ i, (b i).Eye (H i)}
variable {G : Type} [AddCommGroup G] {R : ∀ i, Graded (b i).N G}
variable {m : Air U H} {n : Air U D} {p : Paper R}

/-- A kit of componentwise choices of raw readings. -/
structure Program (e : ∀ i, (b i).Eye (H i)) (m : Air U H)
    (p : Paper R) (n : Air U D) where
  Opt : I → Type
  nonempty (i) : Nonempty (Opt i)
  film (i) : Opt i → Film (e i) (p.ink i).toMedium (D i)
  level (x : ∀ i, Opt i) (X : ∀ i, (b i).N) :
    m.Flat n (fun i => ((film i (x i)).wash (X i)).scale)

namespace Program

variable (P : Program e m p n)

abbrev Pick := ∀ i, P.Opt i

def play (x : P.Pick) : Reel e m p n where
  film i := P.film i (x i)
  level := P.level x

end Program

variable [Serre.Available.{0}]

/-- A finite-rank visible test after assembly. -/
structure Test (e : ∀ i, (b i).Eye (H i)) (m : Air U H) (p : Paper R) where
  src : Strip e m
  tgt : Strip e m
  f : Mor src.obj tgt.obj
  visible : src.Visible p tgt f
  fin : (elen m.plan.cat).rk f ≠ ⊤

namespace Test

variable (t : Test e m p) (v : Reel e m p n)

def read : ℝ :=
  ((elen n.plan.cat).rk (v.map t.src t.tgt t.f)).toReal

theorem map_fin : (elen n.plan.cat).rk (v.map t.src t.tgt t.f) ≠ ⊤ :=
  ne_top_of_le_ne_top t.fin (v.map_bound t.visible)

def score (i) : Score (e i) (p.ink i) where
  src := (t.src i).q.hi
  tgt := (t.tgt i).q.lo
  a := t.visible.choose i
  ok := t.visible.choose_spec.1 i

theorem tendsto : Tendsto (fun i => n.factor i * (t.score i).weight (v.film i))
    U.f (𝓝 (t.read v)) := by
  let a := t.visible.choose
  have := v.map_square t.visible.choose_spec.1 t.visible.choose_spec.2
  have h := n.tendsto_score _ _ _ _ (v.plate t.src).r (v.plate t.tgt).r
    (fun i => (v.film i).sp (a i)) this
  refine ((ENNReal.tendsto_toReal (t.map_fin v)).comp h).congr fun i => ?_
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (mul_nonneg (n.nonneg i) (gap_nonneg ..)),
    ← ((v.plate t.src).paints i).hi, ← ((v.plate t.tgt).paints i).lo]
  rfl

end Test

namespace Program

variable (P : Program e m p n)
variable {D' : I → Heart} {n' : Air U D'}
variable (v : Reel e m p n')

omit [Serre.Available] in
/-- Lower order on a reel relative to a program. The weak version (`full = False`)
tests only monotone linear combinations. -/
def Contrast (full : Prop := False) : Prop :=
  ∀ (J : Type) [Finite J] (l : (J → ℝ) →ₗ[ℝ] ℝ), (Monotone l ∨ full) →
    ∀ᶠ i in U.f, ∀ (s : J → Score (e i) (p.ink i)) (a : ℝ),
      l (fun j => n'.factor i * (s j).weight (v.film i)) < a →
      ∃ x, l (fun j => n.factor i * (s j).weight (P.film i x)) < a

variable {P v} {full : Prop}

theorem Contrast.exists_pick (h : P.Contrast v full) {J : Type} [Finite J]
    (t : J → Test e m p) (l : (J → ℝ) →ₗ[ℝ] ℝ) (hl : Monotone l ∨ full)
    (a : ℝ) (ha : l (fun j => (t j).read v) < a) :
    ∃ x, l (fun j => (t j).read (P.play x)) < a := by
  obtain ⟨r,hr,hr'⟩ := exists_between ha
  have lim {D'' : I → Heart} {u : Air U D''} (w : Reel e m p u) :
      Tendsto (fun i => l (fun j => u.factor i * ((t j).score i).weight (w.film i)))
        U.f (𝓝 (l (fun j => (t j).read w))) :=
    (l.continuous_of_finiteDimensional.tendsto _).comp
      (tendsto_pi_nhds.mpr fun j => (t j).tendsto w)
  have : ∀ᶠ i in U.f, ∃ x, l (fun j =>
      n.factor i * ((t j).score i).weight (P.film i x)) < r := by
    filter_upwards [h J l hl, (lim v).eventually (gt_mem_nhds hr)] with i hi hi'
    exact hi _ _ hi'
  have inst := P.nonempty
  obtain ⟨s,hs,hs'⟩ := eventually_iff_exists_mem.mp this
  choose! x hx using hs'
  refine ⟨x, lt_of_le_of_lt (le_of_tendsto (lim (P.play x)) ?_) hr'⟩
  filter_upwards [hs] with i hi
  exact (hx i hi).le


theorem Contrast.exact (h : P.Contrast v full)
    {r s t : Strip e m} {f g}
    (hf : r.Visible p s f) (hg : s.Visible p t g)
    (fin : elen m.plan.cat s.obj ≠ ⊤) (z : f ≫ₐ g = 0)
    (he : ∀ x, ExactA ((P.play x).map r s f) ((P.play x).map s t g)) :
    ExactA (v.map r s f) (v.map s t g) := by
  have hs : elen n'.plan.cat (v.read s) ≠ ⊤ := by rwa [v.elen_read]
  let x : Test e m p := ⟨_, _, _, hf, ne_top_of_le_ne_top fin (Length.rk_le_tgt ..)⟩
  let y : Test e m p := ⟨_, _, _, hg, ne_top_of_le_ne_top fin (Length.rk_le_src ..)⟩
  let a := (elen m.plan.cat s.obj).toReal
  apply exact_of_erank_ge (by rw [← v.map_seq hf hg, z, v.map_zero]) hs
  rw [v.elen_read, ← ENNReal.toReal_le_toReal fin (ENNReal.add_ne_top.mpr
    ⟨x.map_fin v, y.map_fin v⟩), ENNReal.toReal_add (x.map_fin v) (y.map_fin v)]
  change a ≤ x.read v + y.read v
  by_contra! k
  let π : Bool → (Bool → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj
  let l := π false + π true
  have hl : Monotone l := fun _ _ h => add_le_add (h _) (h _)
  obtain ⟨b,hb⟩ := h.exists_pick (cond · y x) l (.inl hl) a k
  have eq := congrArg ENNReal.toReal ((elen _).rk_add (he b))
  rw [ENNReal.toReal_add (x.map_fin _) (y.map_fin _), Reel.elen_read] at eq
  exact hb.ne eq

end Program
end OAI.NumberTheory.Langlands.LatticeModifications.Coat
