module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Flicker
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting
public import OAI.NumberTheory.Langlands.Serre.AbelDefs
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.World
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost

/-!
# Invariance of annual scores

Shortages compare through fog across ticket-admitted maps.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open PIT Filter
open scoped Ac Topology ENNReal
variable {J : Type} [Finite J]

namespace Movie

variable {B : Bench} {p : Lamp B} (m : Movie p J)

public theorem cost_nonneg : 0 ≤ m.cost :=
  add_nonneg (p.film.nonneg _) (p.film.nonneg _)

theorem blow_cost (g : p.Good) (D : B.N) :
    (m.blow D).cost = m.cost * B.rank D := by
  classical
  have test' (b) : (m.blow D).test b = p.wr (m.test b) D := by
    dsimp only [blow, test]
    generalize (@Finset.univ J (Fintype.ofFinite J)) = s
    induction s using Finset.induction with
    | empty => simp only [Finset.inf_empty, g.bright.wr_top]
    | insert j s _ ih =>
      rw [Finset.inf_insert, ih, Finset.inf_insert, g.bright.wr_inf, g.bright.wr_pull,
        Active.wr_passive]
  rw [cost, cost, test', test']
  dsimp only [blow]
  rw [← g.bright.wr_top m.X D, g.deep_wr m.X D, g.ν_defect_wr,
    g.ν_defect_wr, add_mul]

end Movie

namespace Ticket

variable {I : Type} {M : Machine I} (t : Ticket I)
variable {L : Lamps M} (m : ∀ i, Movie (L i) J)

public lemma tends :
    Tendsto (fun i => ENNReal.ofReal ((m i).cost / t.cash i)) t.U.f (𝓝 (t.score L m)) :=
  (t.U.ultra.map _).le_nhds_lim

public lemma score_congr {m' : ∀ i, Movie (L i) J}
    (h : ∀ᶠ i in t.U.f, (m i).cost = (m' i).cost) :
    t.score L m = t.score L m' :=
  tendsto_nhds_unique (t.tends m) ((t.tends m').congr'
    (h.mono fun _ e => by rw [← e]))

public theorem score_blow (good : ∀ i, (L i).Good)
    (D : Battery M) (d : RankOne M t.U D) :
    t.score L (fun i => (m i).blow (D i)) = t.score L m :=
  t.score_congr _ (d.mono fun _ e => by rw [Movie.blow_cost _ (good _), e, mul_one])

/-! ## Fog -/

abbrev haze (L : Lamps M) : Fog I where
  U := t.U
  p i := (L i).film
  u := t.cash
  pos := t.pos

variable [Serre.Available.{0}]
variable {X Y Z : Battery M} (f : ∀ i, Mor (X i) (Y i)) (P : ∀ i, (L i).Cut (X i))
    (Q : ∀ i, (L i).Cut (Y i))

abbrev view (L : Lamps M) (f : ∀ i, Mor (X i) (Y i)) :=
  (t.haze L).fuse.map (fun i => (L i).eval.map (f i))

abbrev see (P : ∀ i, (L i).Cut (X i)) :=
  (t.haze L).fuse.cut P

lemma view_seq (L : Lamps M) (g : ∀ i, Mor (Y i) (Z i)) :
    t.view L (fun i => f i ≫ₐ g i) = t.view L f ≫ₐ t.view L g := by
  simp only [view, AF.map_seq, Fuse.map_seq]

lemma admits_iff : t.admits L f ↔ (t.view L f).IsIso := by
  rw [Mor.isIso_iff, view, Fog.map_monic_iff, Fog.map_epic_iff]
  rfl

lemma carries_iff :
    t.carries L f P Q ↔ (t.view L f).push (t.see P) = t.see Q := by
  rw [view, see, see, ← Fuse.cut_push, le_antisymm_iff, Fog.cut_le, Fog.cut_le]
  rfl

abbrev vis (L : Lamps M) (X : Battery M) :=
  (t.haze L).fuse.obj fun i => (L i).eval (X i)

lemma defect_cost
    {P Q : ∀ i, (L i).Cut (X i)}
    {P' Q' : ∀ i, (L i).Cut (Y i)}
    {k : Mor (t.vis L X) (t.vis L Y)} (ik : k.IsIso)
    (p : k.push (t.see P) = t.see P')
    (q : k.push (t.see Q) = t.see Q') :
    (t.haze L).ν ((t.haze L).fuse.obj (fun i => (P i).defect (Q i))) =
      (t.haze L).ν ((t.haze L).fuse.obj (fun i => (P' i).defect (Q' i))) := by
  let a : (t.haze L).fuse.Seam (fun i => (L i).eval (X i)) (t.vis L Y) := ⟨ik.iso⟩
  have p : a.Cut P (t.see P') := p
  have q : a.Cut Q (t.see Q') := q
  exact ((t.haze L).ν_iso (p.defect_iso q).some).trans ((t.haze L).ν_cut_defect P' Q')

lemma depth (L : Lamps M) (X : Battery M) :
    t.see (fun i => (L i).deep ((L i).eval (X i))) =
      ((t.haze L).depth (t.vis L X)).range :=
  (t.haze L).fuse.cut_range _

theorem score_eq :
    t.score L m =
      (t.haze L).ν ((t.haze L).fuse.obj (fun i => Sb.defect ⊤ ((m i).test false))) +
      (t.haze L).ν ((t.haze L).fuse.obj
        (fun i => Sb.defect ((m i).test true) ((L i).deep _))) := by
  apply tendsto_nhds_unique (t.tends m)
  refine (((t.haze L).tendsto_cost _).add ((t.haze L).tendsto_cost _)).congr ?_
  intro i
  erw [← ENNReal.ofReal_add ((t.haze L).nonneg ..) ((t.haze L).nonneg ..),
    Movie.cost, add_div]
  rfl

theorem score_iso {n : ∀ i, Movie (L i) J}
    {k : Mor (t.vis L (fun i => (m i).X)) (t.vis L (fun i => (n i).X))}
    (ik : k.IsIso)
    (hk : ∀ b, k.push (t.see (fun i => (m i).test b)) = t.see (fun i => (n i).test b)) :
    t.score L m = t.score L n := by
  rw [score_eq, score_eq]
  refine congrArg₂ (· + ·) (t.defect_cost ik ?_ (hk _)) (t.defect_cost ik (hk _) ?_)
  · rw [see, see, Fuse.cut_top, Fuse.cut_top, Mor.push_top, ik.epic.range]
  · rw [depth, depth, ← Mor.range_seq, ← Fog.natural, ik.epic.range_seq]

/-- Annual movie comparison along a map on sources and a map on targets. -/
public theorem compare {n : ∀ i, Movie (L i) J}
    (f : ∀ i, Mor (m i).X (n i).X)
    (g : ∀ i, Mor (m i).Y (n i).Y)
    (a : t.admits L f) (b : t.admits L g)
    (sq : ∀ j, ∀ᶠ i in t.U.f, (m i).run j ≫ₐ g i = f i ≫ₐ (n i).run j)
    (cuts : ∀ j c, t.carries L g (fun i => (m i).target j c) (fun i => (n i).target j c)) :
    t.score L m = t.score L n := by
  classical
  have square (j) : t.view L (fun i => (m i).run j) ≫ₐ t.view L g =
      t.view L f ≫ₐ t.view L (fun i => (n i).run j) := by
    rw [← view_seq, ← view_seq]
    exact (t.haze L).map_congr ((sq j).mono fun _ e => congrArg _ e)
  rw [t.admits_iff] at a b
  apply t.score_iso _ a
  intro c
  rw [← a.epic.pull_injective.eq_iff, a.monic.pull_push, see, see]
  simp only [Movie.test, Fuse.cut_finset_inf]
  generalize (@Finset.univ J (Fintype.ofFinite J)) = s
  induction s using Finset.induction with
  | empty => simp only [Finset.inf_empty, Mor.pull_top]
  | insert j s _ ih =>
    have ij := (t.carries_iff ..).mp (cuts j c)
    unfold see at ij
    rw [Finset.inf_insert, Finset.inf_insert, Mor.pull_inf, ih]
    congr 1
    rw [Fuse.cut_pull, Fuse.cut_pull, ← Mor.seq_pull, ← square, Mor.seq_pull,
      ← ij, b.monic.pull_push]

variable {t f P Q}

public lemma admits.seq {g : ∀ i, Mor (Y i) (Z i)}
    (hf : t.admits L f) (hg : t.admits L g) :
    t.admits L (fun i => f i ≫ₐ g i) := by
  rw [admits_iff] at *
  rw [view_seq]
  exact hf.seq hg

public lemma carries.seq {g : ∀ i, Mor (Y i) (Z i)} {R : ∀ i, (L i).Cut (Z i)}
    (hf : t.carries L f P Q) (hg : t.carries L g Q R) :
    t.carries L (fun i => f i ≫ₐ g i) P R := by
  rw [carries_iff] at *
  rw [view_seq, Mor.seq_push, hf, hg]

public lemma admit_iso (h : ∀ i, (f i).IsIso) : t.admits L f := by
  rw [admits_iff]
  exact (t.haze L).map_isIso (.of_forall fun i => (L i).eval.map_isIso (h i))

public lemma carry_exact (h : ∀ i, ((L i).eval.map (f i)).push (P i) = Q i) :
    t.carries L f P Q := by
  rw [carries_iff, see, view, ← Fuse.cut_push]
  exact (t.haze L).cut_congr (.of_forall h)

end Ticket

namespace Ticket

variable {I : Type} {M : Machine I}
variable {L : Lamps M} {t u : Ticket I}
variable {X Y D : Battery M} {f : ∀ i, Mor (X i) (Y i)} {P : ∀ i, (L i).Cut (X i)}
    {Q : ∀ i, (L i).Cut (Y i)}

/-- Change of ticket for whiskering (allow a fixed constant factor). -/
@[expose] public def Backs (t : Ticket I) (D : Battery M) (u : Ticket I) : Prop :=
  u.U = t.U ∧ ∃ c : ℝ, ∀ᶠ i in t.U.f,
    t.cash i * (M.bench i).rank (D i) = c * u.cash i

lemma negligible.on {a b : ∀ i, (L i).C} (h : t.negligible L a)
    (w : t.Backs D u)
    (e : ∀ i, (L i).ν (b i) = (L i).ν (a i) * (M.bench i).rank (D i)) :
    u.negligible L b := by
  obtain ⟨ut, c, hc⟩ := w
  rw [negligible, ut]
  rw [negligible] at h
  have := h.mul_const c
  rw [zero_mul] at this
  refine this.congr' (hc.mono fun i hi => ?_)
  dsimp only
  rw [e]
  field_simp [(t.pos i).ne', (u.pos i).ne']
  rw [mul_assoc, mul_assoc, hi]

public lemma Backs.self (h : RankOne M t.U D) : t.Backs D t :=
  ⟨rfl, 1, h.mono fun _ e => by rw [e, mul_one, one_mul]⟩

public lemma admits.wr (a : t.admits L f) (w : t.Backs D u) (g : ∀ i, (L i).Good) :
    u.admits L (fun i => f i ▷ₐ D i) := by
  refine ⟨a.1.on w (fun i => ?_), a.2.on w (fun i => ?_)⟩
  · rw [← Bench.Eye.map_passive, ← (M.bench i).A.wr_passive,
      (g i).ν_ker, ← Bench.Eye.map_passive, (g i).ν_ker,
      (g i).short_wr, (g i).ν_tensor, sub_mul]
  · rw [← Bench.Eye.map_passive, ← (M.bench i).A.wr_passive,
      Lamp.ν_coker, ← Bench.Eye.map_passive, Lamp.ν_coker,
      (g i).short_wr, (g i).ν_tensor, sub_mul]

public lemma carries.wr (a : t.carries L f P Q) (w : t.Backs D u) (g : ∀ i, (L i).Good) :
    u.carries L (fun i => f i ▷ₐ D i)
      (fun i => (L i).wr (P i) (D i)) (fun i => (L i).wr (Q i) (D i)) := by
  refine ⟨a.1.on w (fun i => ?_), a.2.on w (fun i => ?_)⟩ <;>
    dsimp only <;>
    rw [← (g i).ν_defect_wr, (g i).bright.wr_push, Active.wr_passive]

end Ticket

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
