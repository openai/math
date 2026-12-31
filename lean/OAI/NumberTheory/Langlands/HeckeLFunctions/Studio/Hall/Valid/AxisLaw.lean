module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Hall
import OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Hall.Dispatch
import OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama.Tracks
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Axes laws from a valid panoramic studio
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Hall.Valid

open scoped Ac
open FundamentalCurve Pairing Shadow TimeGroup _root_.CategoryTheory

variable {C : Ac.{0}} [Tensor C]
  {S T : Scope C} {k : Type} [Field k] {U : Studio T k} {n : ℕ}
  {B : U.Hall S n} (u : U.Valid) (b : B.Valid)
include u b
open Filter Topology

omit u in
lemma pres (w : U.pool.Word) :
    Scores.Pres B.W.score B.s (U.W.size w.obj)⁻¹ (B.put w) := by
  have he : U.W.size w.obj = B.W.size (B.relabel w).obj := B.size (U.obj w)
  rw [he]
  exact b.good.pres (B.relabel w)

lemma rank {x y} (p : B.Projects x y) (i) :
    Tendsto (fun m => U.s.rank (y (B.P.z i m))) B.P.U.f (𝓝 (B.s.rank x)) := by
  obtain ⟨w,f,g,h,rfl,rfl⟩ := p
  have hx : B.s.rank (B.put w f) = S.rank f * (U.W.size w.obj)⁻¹ :=
    ((b.pres w).rank f).trans (congrArg (· * _) (B.d.rank f))
  rw [hx]
  exact ((h.rank i).mul_const _).congr fun m =>
    ((u.good.pres w).rank _ |>.trans (congrArg (· * (U.W.size w.obj)⁻¹) (U.d.rank (g _)))).symm

variable {a : B.Action} (h : a.Sync)
include h

def face (i) : a.axes.Face i where
  l := B.P.U.ultra
  z := B.P.z i
  here := b.here i
  bound := b.bound i
  escape s hs := b.air.escape s hs i
  rank y := b.rank u (h.read y) i

lemma axis_both (i) {x} (hx : U.s.rat x) :
    B.s.rat (a.axis i x) ∧ B.s.height (a.axis i x) = U.s.height x := by
  obtain ⟨I,hi⟩ := U.m.cover x
  obtain ⟨w,rfl⟩ := U.pool.exists_word I
  obtain ⟨g,f,hg,hf,rfl,e⟩ := b.axis_word u h (w := w) i hx hi
  obtain ⟨fr,eq⟩ := b.unary hf hg
  rw [← e]
  exact ⟨(b.pres w).rat_iff.mpr fr,
    ((b.pres w).height fr).trans (((u.good.pres w).height hg).trans
      (congrArg (· * _) eq.symm)).symm⟩

omit u b h in
lemma compare {x y x' y'}
    (p : B.Projects x y) (q : B.Projects x' y') (e : ∀ t, y t = y' t) :
    x = x' :=
  (funext e ▸ p : B.Projects x y').eq q

public theorem sync_law : a.Law := by
  let : Scores.Play U.m U.s := u.kit.play
  refine ⟨h,?_,fun i => ⟨b.face u h i⟩⟩
  refine
   { laws := b.laws
     good := b.good
     play := b.play
     regular := b.regular
     carries := b.carries
     rat x := by
       obtain ⟨I,hi⟩ := x.prop
       obtain ⟨w,rfl⟩ := U.pool.exists_word I
       obtain ⟨g,f,hg,hf,_,e⟩ := b.read_word u h (w := w) x hi
       exact e ▸ (b.pres w).rat_iff.mpr (b.rat hf hg)
     supp {x I} hx := by
       obtain ⟨w,rfl⟩ := U.pool.exists_word I
       obtain ⟨_,f,_,_,_,e⟩ := b.read_word u h (w := w) x hx
       exact e ▸ B.stable.mem (B.relabel w) f
     move x p := (h.read _).eq ((h.read x).move p)
     unit := by
       let : U.K.s.Play U.K.g.model := u.kit.play
       let : Scores.Play a.axes.d a.axes.s := b.play
       exact fun {x} C => (b.face u h B.P.inhabited.some).unit C
     unary i {x y} hx hy := compare (h.read _) (h.axis i hx.rat) hy
     axis_rat i {x} hx := (b.axis_both u h i hx).1
     axis_height i {x} hx := (b.axis_both u h i hx).2
     axis_rank i {x} hx := tendsto_nhds_unique (b.rank u (h.axis i hx) i)
       (tendsto_const_nhds.congr (fun _ => (U.s.rank_tr _ hx).symm))
     axis_supp i {x I} hx hy := by
       obtain ⟨w,rfl⟩ := U.pool.exists_word I
       obtain ⟨_,f,_,_,_,e⟩ := b.axis_word u h (w := w) i hx hy
       change a.axis i x ∈ B.m.onWord _
       exact e ▸ B.stable.mem (B.relabel w) f
     axis_add i {x y} hx hy :=
       compare (h.axis i (U.s.rat_add hx hy)) ((h.axis i hx).add (h.axis i hy))
         (fun _ => U.s.tr_add _ hx hy)
     axis_mul i {x y} hx hy :=
       compare (h.axis i (U.s.mul.rat hx hy)) ((h.axis i hx).mul (h.axis i hy))
         (fun _ => U.s.mul.tr _ hx hy)
     axis_smul i c :=
       compare (h.axis i (U.s.clear_algebraMap c).rat) (b.projects_scalar u c)
         (fun _ => U.s.tr_clear _ (U.s.clear_algebraMap c))
     axis_move i p {x} hx :=
       compare (h.axis i ((U.s.pres_move p).rat hx)) ((h.axis i hx).move p)
         (fun _ => (U.s.pres_move p).tr _ hx)
   }

omit h in
public theorem exists_law : ∃ a : B.Action, a.Law :=
  let ⟨a,h⟩ := b.sync u
  ⟨a,b.sync_law u h⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Hall.Valid
