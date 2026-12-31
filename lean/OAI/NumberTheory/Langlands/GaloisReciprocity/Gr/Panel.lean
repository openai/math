module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
public import OAI.NumberTheory.Langlands.RankSpan

/-!
# Raw readings through a passage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
  {A A' A'' : ∀ i, (R i).Bundle} {B B' B'' : S.Bundle}

/-- Raw readings in a passage and transport of visible readings. -/
structure Panel (q : Bridge p A B) where
  Raw : Type
  [lat : CompleteLattice Raw]
  [rank : Ranked Raw]
  [ok : CutOK Raw]
  span : RankSpan Raw B.Cut
  lim : RankLimit U (fun i => (A i).Cut) 1 Raw
  surj : Function.Surjective lim
  cut (x y) : q.Cut x y ↔ ∃ z, span.src z = lim x ∧ span.dst z = y

namespace Panel

attribute [instance] lat rank ok

private def leg {T : Arith} (m : Map S T) (X : S.G) :
    RankHom (Sb X) (Sb (m.g X)) where
  toFun := m.g.sub
  map_top' := m.g.sub_top
  map_bot' := m.g.sub_bot
  map_sup' := m.exactG.sub_sup
  map_inf' := m.exactG.sub_inf
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := (m.rk_g_sub x).trans (one_mul _).symm

private def arrive {X Y : S.G} (e : IsoA X Y) : RankHom (Sb X) (Sb Y) where
  toFun := e.sub
  map_top' := map_top e.sub
  map_bot' := map_bot e.sub
  map_sup' := map_sup e.sub
  map_inf' := map_inf e.sub
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := ((len _).sb_push_monic e.hom_monic x).trans (one_mul _).symm

instance (q : Bridge p A B) : Nonempty (Panel q) :=
  letI := p.core.coherent
  letI := p.core.coherent_wide
  ⟨{
    Raw := Sb (p.s.g q.mid.gen)
    lim := p.core.wideRankLimit q.ui
    surj := p.core.wide_surjective q.ui
    span := {
      Mid := q.mid.Cut
      src := leg p.s _
      dst := (arrive q.right).comp (leg p.outMap _)
      src_scale := rfl
      dst_scale := one_mul _
    }
    cut := fun _ _ => Iff.rfl
  }⟩

variable {q : Bridge p A B} {q' : Bridge p A' B'}
  (m : Panel q) (n : Panel q')

theorem cut_iff (x y) :
    q.Cut x y ↔ m.span.Visible (m.lim x) ∧ m.span.send (m.lim x) = y := by
  rw [m.cut]
  constructor
  · rintro ⟨z, e, rfl⟩
    rw [← e]
    exact ⟨m.span.visible_src z, m.span.send_src z⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, h.src_lift, rfl⟩

variable (f : ∀ i, Mor (A i).obj (A' i).obj)

abbrev direct (f : ∀ i, Mor (A i).obj (A' i).obj) (x : ∀ i, (A i).Cut) :=
  fun i => ((A i).map (A' i) (f i)).push (x i)

private theorem gap_direct (x y) :
    gap (n.lim (direct f x)) (n.lim (direct f y)) ≤ gap (m.lim x) (m.lim y) := by
  apply le_of_tendsto_of_tendsto' (n.lim.tendsto_gap ..) (m.lim.tendsto_gap ..)
  intro i
  simp only [Pi.one_apply, one_mul]
  exact ((A i).map _ (f i)).gap_push ..

private theorem direct_eq {x y} (h : m.lim x = m.lim y) :
    n.lim (direct f x) = n.lim (direct f y) := by
  rw [← rdist_eq_zero]
  have h' : rdist (n.lim (direct f x)) (n.lim (direct f y)) ≤ rdist (m.lim x) (m.lim y) :=
    add_le_add (m.gap_direct n f x y) (m.gap_direct n f y x)
  rw [h, rdist_self] at h'
  exact le_antisymm h' (rdist_nonneg ..)

def push (x : m.Raw) : n.Raw :=
  n.lim (direct f (m.surj x).choose)

theorem push_lim (x) : m.push n f (m.lim x) = n.lim (direct f x) :=
  m.direct_eq n f (m.surj _).choose_spec

theorem push_gap (x y) : gap (m.push n f x) (m.push n f y) ≤ gap x y := by
  obtain ⟨x, rfl⟩ := m.surj x
  obtain ⟨y, rfl⟩ := m.surj y
  rw [push_lim, push_lim]
  exact m.gap_direct n f x y

theorem push_sup (x y) : m.push n f (x ⊔ y) = m.push n f x ⊔ m.push n f y := by
  obtain ⟨x, rfl⟩ := m.surj x
  obtain ⟨y, rfl⟩ := m.surj y
  rw [← map_sup m.lim, push_lim, push_lim, push_lim, ← map_sup n.lim]
  exact congrArg n.lim (funext fun i => Mor.push_sup ..)

theorem push_visible (x) (h : m.span.Visible x) :
    n.span.Visible (m.push n f x) ∧
    n.span.send (m.push n f x) = (B.map B' (q.mor q' f)).push (m.span.send x) := by
  obtain ⟨x, rfl⟩ := m.surj x
  rw [push_lim, ← n.cut_iff]
  exact (q.GenMor_mor q' f).push ((m.cut_iff ..).mpr ⟨h, rfl⟩)

theorem push_id : m.push m (fun _ => aid _) = id := by
  funext x
  obtain ⟨x, rfl⟩ := m.surj x
  rw [push_lim, id_eq]
  refine congrArg m.lim (funext fun i => ?_)
  simp only [direct, Bundle.map_aid, Mor.aid_push]

theorem push_congr (g) (h : ∀ᶠ i in U.f, f i = g i) : m.push n f = m.push n g := by
  funext x
  obtain ⟨x, rfl⟩ := m.surj x
  rw [push_lim, push_lim]
  exact n.lim.congr (h.mono fun i => congrArg (fun a => ((A i).map (A' i) a).push (x i)))

theorem push_seq {q'' : Bridge p A'' B''} (l : Panel q'') (g) :
    m.push l (fun i => f i ≫ₐ g i) = n.push l g ∘ m.push n f := by
  funext x
  obtain ⟨x, rfl⟩ := m.surj x
  rw [Function.comp_apply, push_lim, push_lim, push_lim]
  refine congrArg l.lim (funext fun i => ?_)
  simp only [direct, (A i).map_seq (A' i), Mor.seq_push]

end Panel

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
