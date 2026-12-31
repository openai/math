module

public import OAI.NumberTheory.Langlands.Low.Basin.Flavor
public import OAI.NumberTheory.Langlands.Wires.Restrict
import OAI.NumberTheory.Langlands.Length.H
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Wires.ThroughBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# The union of chart images in an ambient through amplifier

Between widths the amplifier compatibility gives restriction. For
projection of countably many cuts represent them all from one chart,
then close a passive projection playing after a further stabilization.
Thus this union is a subsystem admitting rich restriction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Low

open scoped Ac

namespace Basin

open CategoryTheory.Langlands

open Filter

variable {N C : Ac.{0}} [Tensor N]
  [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
variable {S : Store.{0}} {B : ChartBook S}
variable {F : TFun N (FB C)} {K : PackOn B N}
variable {X Y : N} {d c : ℝ}

variable (M : Basin F K) (hd : 0 < d) (i : B.Chart)
local notation "R" X:max => F (K.bat i ⊗ₒ X)

def Serves (p : Sb (M.W.eval d X)) (i : B.Chart) : Prop :=
  ∀ hd : 0 < d, ∃ q, M.close hd i q = p

def Mem (p : Sb (M.W.eval d X)) : Prop :=
  ∀ᶠ i in B.tails, M.Serves p i

theorem close_mem (q : Sb (win d (R X))) : M.Mem (M.close hd i q) := by
  refine (B.eventually_le i).mono fun j h _ => ?_
  obtain ⟨k, s⟩ := B.exists_prefix h
  exact ⟨_, M.close_implant hd i s q⟩

theorem mem (p : Sb (M.W.eval d X)) (hn : d ≤ 0) : M.Mem p :=
  Eventually.of_forall fun _ hd => False.elim (hd.not_ge hn)

theorem extract {p : Sb (M.W.eval d X)} (h : M.Mem p) :
    ∃ i q, M.close hd i q = p := by
  obtain ⟨i, hi⟩ := Eventually.exists h
  exact ⟨i, hi hd⟩

/-- Subsystem of cuts that close from some chart. -/
def union : M.W.Subsystem (AF.id N) where
  allowed d := {
    mem := M.Mem
    top := Eventually.of_forall fun i hd => ⟨_, (M.amp hd).close_top i⟩
    bot := Eventually.of_forall fun i hd => ⟨_, (M.amp hd).close_bot i⟩
    sup {X p q} h k := by
      refine (Eventually.and h k).mono fun i hi hd => ?_
      obtain ⟨p, rfl⟩ := hi.1 hd
      obtain ⟨q, rfl⟩ := hi.2 hd
      exact ⟨_, (M.amp hd).close_sup i p q⟩
    inf {X p q} h k := by
      refine (Eventually.and h k).mono fun i hi hd => ?_
      obtain ⟨p, rfl⟩ := hi.1 hd
      obtain ⟨q, rfl⟩ := hi.2 hd
      exact ⟨_, (M.amp hd).close_inf i p q⟩
    map f _ h := by
      refine Eventually.mono h fun i hi hd => ?_
      obtain ⟨p, rfl⟩ := hi hd
      exact ⟨_, (M.amp hd).close_map i f p⟩
    pre f _ h := by
      refine Eventually.mono h fun i hi hd => ?_
      obtain ⟨p, rfl⟩ := hi hd
      exact ⟨_, (M.amp hd).close_pre i f p⟩
  }

theorem mem_cyl {p : Sb (M.W.eval d X)} (h : M.Mem p) (Y) :
    M.Mem ((M.tap hd).cyl Y p) := by
  obtain ⟨i, p, rfl⟩ := M.extract hd h
  exact (M.hide hd i).cyl p Y ▸ M.close_mem hd i _

theorem closeArr_mem (g : Mor (win d (R X)) (win d (R Y))) :
    M.union.Arr (X := X) (Y := Y) (M.closeArr hd i g) := by
  change M.Mem ((M.W.eval d).graphSb _)
  rw [← M.close_graph]
  exact M.close_mem ..

private theorem compat : M.union.Compatible := by
  intro d c le X p
  change M.Mem ((M.W.down le X).pull p) ↔ M.Mem p
  rcases le_or_gt c 0 with h|h
  · rw [M.cut_eq h p ⊤, Mor.pull_top]
    exact iff_of_true ((M.union.allowed d).top (X := X)) (M.mem _ h)
  constructor
  · intro e
    obtain ⟨i, q, eq⟩ := M.extract (h.trans_le le) e
    have m := M.close_mem h i ((down _ le).push q)
    rw [M.close_push, eq, (M.W.down_epic le X).push_pull] at m
    exact m
  · intro e
    obtain ⟨i, p, rfl⟩ := M.extract h e
    rw [← M.close_pull]
    exact M.close_mem ..

theorem central : M.union.Central := by
  intro t X d
  rcases le_or_gt d 0 with h|h
  · exact M.mem _ h
  · change M.union.Arr (X := X) (Y := X) (tau t (M.W.eval d X))
    rw [← M.closeArr_tau h B.empty]
    exact M.closeArr_mem ..

private theorem covers (a : FromPack F K) : M.union.Covers := by
  intro X d p h
  rcases le_or_gt d 0 with hd|hd
  · exact ⟨X, 0, M.mem _ hd, M.cut_eq hd ..⟩
  obtain ⟨i, p, rfl⟩ := M.extract hd h
  obtain ⟨j, k, s, Y, g, hg⟩ := a.cover X i hd p
  refine ⟨Y, M.closeArr hd k g, M.closeArr_mem .., ?_⟩
  exact (M.closeArr_range hd k g).trans (by rw [hg, M.close_implant])

theorem closeMat_mem (f : Mor (R X) (R Y)) :
    M.union.Through (X := X) (Y := Y) (M.closeMat i f) := by
  intro d
  rcases le_or_gt d 0 with hd|hd
  · exact M.mem _ hd
  · change M.union.Arr (X := X) (Y := Y) (M.W.coeff (M.closeMat i f) d)
    rw [M.coeff_closeMat hd]
    exact M.closeArr_mem ..

private theorem profile_zero (x : M.D) (h : len M.D x ≤ 0) (t) :
    (len M.D).profile x t = 0 := by
  have E w := le_antisymm (((len _).h_le x w).trans h) ((len _).h_nonneg x w)
  simp [Length.profile, E]

private theorem tiny (h : d ≤ 0) (p : Sb (M.W.eval d X)) (t : ℝ) :
    (len M.D).profile p.obj t = 0 ∧ (len M.D).profile p.quot t = 0 := by
  have E := ((len M.D).isZero (M.zero h X)).le
  exact ⟨M.profile_zero _ (((len _).sb_le p).trans E) _,
    M.profile_zero _ (((len _).epic_le p.proj_epic).trans E) _⟩

variable [DirectedStore S]

theorem common {d : ℕ → ℝ} {p : ∀ n, Sb (M.W.eval (d n) X)}
    (h : ∀ n, M.Mem (p n)) : ∃ i, ∀ n, M.Serves (p n) i :=
  Eventually.exists (eventually_countable_forall.mpr h)

private theorem mds_sub (a : FromPack F K) (X Y : N) (d : ℕ → ℝ)
    (p : ∀ n, Sb (M.W.eval (d n) X)) (h : ∀ n, M.Mem (p n)) :
    ∃ f : M.W.Mat X Y, M.union.Through (X := X) (Y := Y) f ∧ ∀ n t,
      (len M.D).profile ((M.W.coeff f (d n)).push (p n)).obj t =
      min ((len M.D).profile (p n).obj t) (M.W.rank Y) := by
  obtain ⟨i, hi⟩ := M.common h
  obtain ⟨j, k, s, g, hg⟩ := a.mds_sub X Y i
  refine ⟨M.closeMat k g, M.closeMat_mem k g, fun n t => ?_⟩
  rcases le_or_gt (d n) 0 with hd|hd
  · rw [(M.tiny hd ..).1, (M.tiny hd ..).1, min_eq_left (M.W.rank_nonneg _)]
  obtain ⟨r, hr⟩ := hi n hd
  rw [← hr, ← M.close_implant hd i s, M.coeff_closeMat hd, M.closeArr_push,
    M.profile_close_obj, M.profile_close_obj]
  exact hg _ hd r t

private theorem mds_quot (a : FromPack F K) (X Y : N) (d : ℕ → ℝ)
    (p : ∀ n, Sb (M.W.eval (d n) Y)) (h : ∀ n, M.Mem (p n)) :
    ∃ f : M.W.Mat X Y, M.union.Through (X := X) (Y := Y) f ∧ ∀ n t,
      (len M.D).profile (M.W.coeff f (d n) ≫ₐ (p n).proj).range.obj t =
      min ((len M.D).profile (p n).quot t) (M.W.rank X) := by
  obtain ⟨i, hi⟩ := M.common h
  obtain ⟨j, k, s, g, hg⟩ := a.mds_quot X Y i
  refine ⟨M.closeMat k g, M.closeMat_mem k g, fun n t => ?_⟩
  rw [profile_image]
  rcases le_or_gt (d n) 0 with hd|hd
  · rw [(M.tiny hd ..).2, (M.tiny hd ..).2, min_eq_left (M.W.rank_nonneg _)]
  obtain ⟨r, hr⟩ := hi n hd
  rw [← hr, ← M.close_implant hd i s, M.coeff_closeMat hd, M.closeArr_pull,
    M.profile_close_quot, M.profile_close_quot]
  rw [← profile_image]
  exact hg _ hd r t

theorem rich_union [Wires.RestrictionKit.{0}] (a : FromPack F K) :
    M.union.Enough where
  compat := M.compat
  covers := M.covers a
  containsK := Wires.RestrictionKit.containsK_of_central M.central
  projects := {
    has_rank := a.has_rank
    mds_sub := M.mds_sub a
    mds_quot := M.mds_quot a
  }

end Basin
end OAI.NumberTheory.Langlands.Low
