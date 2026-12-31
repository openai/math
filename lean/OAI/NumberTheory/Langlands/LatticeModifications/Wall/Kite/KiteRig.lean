module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.KiteRise
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.AG.Affine

/-! # Securing a cloak -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space QC

namespace Kite
variable {R : Roster} {W : Shape R} {T : Trait W} {l : ℕ} {n : ℕ+}
variable {M : Model (Layer.plain W l) T} {Z : Lug W l} {j : Z.space ⟶ M.space}
  {c d : EStamp M.gd}

def Bands (M : Model (Layer.plain W l) T) (n : ℕ+) (e b : EStamp M.gd) : Prop :=
  ∀ ⦃A⦄ (x : M.space A),
    e.ideal.val x * b.ideal.val x = Ideal.span {M.param.val x ^ (n : ℕ)}

lemma Bands.vertical (m : Bands M n c d) ⦃A⦄ (x : M.space A)
    (h : IsUnit (M.param.val x)) : c.ideal.val x = ⊤ := by
  apply top_unique
  rw [← Ideal.span_singleton_eq_top.mpr (h.pow (n : ℕ)), ← m]
  exact Ideal.mul_le_left

/-- One side of a cloak. -/
structure Fastens (M : Model (Layer.plain W l) T) (c d : EStamp M.gd)
    (Z : Lug W l) (j : Z.space ⟶ M.space) : Prop where
  eqv : Z.act.Equivariant M.act j
  over : j ≫ M.map = Z.map ≫ W.olive l
  closed : ClosedImm j
  pqp : PerfectQP Z.space
  range : Set.range (ptMap j) = c.supp
  strict : Dense (ptMap j ⁻¹' d.suppᶜ)
  sings : ∀ {m} (h : l ≤ m), Sings (Z.rise h)

def olive : W.atlas l ⟶ (Layer.plain W l).sp where
  app x := ⟨(W.olive l).app x, rfl⟩
  naturality _ _ := Subtype.ext ((W.olive l).naturality ..)


private lemma mono_spIncl (M : Model (Layer.plain W l) T) : Mono M.spIncl := by
  refine (pb.isPullback ..).mono_fst_of_mono ?_
  exact (Space.mono_iff_injective _).mpr fun _ _ _ => Subtype.ext

private lemma square {X Y V : Space R.k} (f : V ⟶ X) (g : X ⟶ Y) [Mono g]
    (u : V ⟶ Y) (w : u = f ≫ g) : IsPullback (𝟙 _) f u g :=
  .mk' w (fun _ _ _ e _ => e) (fun _ a _ e => ⟨a, rfl, (cancel_mono g).mp (by rw [Category.assoc, ← w, e])⟩)

namespace Fastens
variable (h : Fastens M c d Z j)

def map : Z.space ⟶ M.special.space :=
  pb.lift j (Z.map ≫ olive) h.over

lemma eqv_map : Z.act.Equivariant M.special.act h.map :=
  M.equivariant_spIncl.post_mono (mono_spIncl M) h.eqv

lemma closed_map : ClosedImm h.map :=
  letI := mono_spIncl M
  h.closed.base (square h.map M.spIncl _ rfl)

lemma pt (x) : ptMap M.spIncl (ptMap h.map x) = ptMap j x := (ptMap_comp ..).symm

lemma range_map : Set.range (ptMap h.map) = (c.pull M.gdSp).supp := by
  have := mono_spIncl M
  rw [EStamp.pull_supp, ← h.range]
  ext
  exact ⟨fun ⟨x, e⟩ => ⟨x, (h.pt _).symm.trans (congrArg _ e)⟩,
    fun ⟨x, e⟩ => ⟨x, injective_ptMap M.spIncl ((h.pt _).trans e)⟩⟩

lemma strict_map :
    Dense (((d.pull M.gdSp).pull h.eqv_map.map).suppᶜ) := by
  rw [EStamp.pull_supp, EStamp.pull_supp]
  convert h.strict using 1
  ext; simp [pt]


include h in
lemma adorn [ChartedAPI R.k] [AmpleAPI] (p : M.Polarized) : Z.Adornment :=
  let sq := square _ _ _ h.over
  ⟨((PQPProper.of_closedImm h.pqp.charted p.charted h.closed).comp p.proper).base sq,
   p.ample.elim fun L a =>
     ⟨L.line.pull h.eqv.map, (a.pull h.closed.affine.quasiAffine).base sq⟩,
   fun b => (h.sings b).1, fun b => (h.sings b).2⟩

end Fastens

lemma Bands.special (m : Bands M n c d) :
    (c.pull M.gdSp).supp ∪ (d.pull M.gdSp).supp = Set.univ := by
  rw [← EStamp.mul_supp, ← EStamp.pull_mul]
  apply Set.eq_univ_of_forall
  intro x
  induction x with | point A x p =>
    rw [EStamp.supp, Set.mem_compl_iff, EStamp.pull_ideal, EStamp.mul_ideal, QIdeal.mem_good, not_not,
      QIdeal.val_pull, QIdeal.val_mul, m, M.param_sp, zero_pow n.pos.ne', Ideal.span_singleton_eq_bot.mpr rfl]
    exact bot_le


def Bands.cloak [ChartedAPI R.k] [AmpleAPI] (m : Bands M n c d) (p : M.Polarized)
    {S Q : Lug W l} {s : S.space ⟶ M.space} {q : Q.space ⟶ M.space}
    (hs : Fastens M d c S s) (hq : Fastens M c d Q q) : Cloak M n where
  S := S
  Q := Q
  adornS := hs.adorn p
  adornQ := hq.adorn p
  e := c
  b := d
  s := hs.map
  q := hq.map
  s_equivariant := hs.eqv_map
  q_equivariant := hq.eqv_map
  s_base := rfl
  q_base := rfl
  mul := m
  vertical := m.vertical
  s_closed := hs.closed_map
  q_closed := hq.closed_map
  range := hq.range_map
  b_range := hs.range_map
  strict := hs.strict_map
  b_strict := hq.strict_map
  cover := by rw [hs.range_map, hq.range_map, Set.union_comm, m.special]

lemma closed_smooth_pqp [ChartedAPI R.k] {X Y : Space R.k} [IsPerfect R.p X] {f : X ⟶ Y}
    (hf : ClosedImm f) (hy : PerfectQP Y) (hs : ∃ d, SmoothModel R.p X d) :
    PerfectQP X := by
  have := hy.qcSepScheme
  have := hf.representable.scheme
  obtain ⟨d, -, Z, q, -, -, a, ha⟩ := hs
  have := ha.isIso
  exact .of_iso (asIso a).symm (q.perfection _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite
