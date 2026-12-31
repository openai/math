module

public import OAI.NumberTheory.Langlands.Junction
public import OAI.NumberTheory.Langlands.Spec
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.WireSys.Spec.SpecIso
import OAI.NumberTheory.Langlands.WireSys.ULExist

/-!
Forwarding junctions through variable specializations. We allow a
simultaneous reindexing (pullback to a finer frame).
Validity need only check that the pairwise metric does not collapse.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Junction
open Filter Topology

universe u
variable {K : Ac.{u}} [Tensor K] {I J : Type} {X : K}
variable {S : WireSys K} {T : I → WireSys K} {R : J → WireSys K}

def relaySpec (g : S.Junction T) (V : UFrame J) (r : J → I)
    (f : ∀ j, (T (r j)).Spec (R j)) : S.Junction R where
  rel p y := ∃ x, g.rel p x ∧
    Tendsto (fun j => dist ((f j).sp (x (r j))) (y j)) V.f (𝓝 0)

variable {g : S.Junction T} {U : UFrame I} {V : UFrame J} {r : J → I}
variable (f : ∀ j, (T (r j)).Spec (R j))

theorem relaySpec_rel (V : UFrame J) {p : S.pred X} {x}
    (hx : g.rel p x) :
    (g.relaySpec V r f).rel p (fun j => (f j).sp (x (r j))) :=
  ⟨x, hx, by simp⟩

theorem Valid.relaySpec [RankQuotients.{u}]
    (hg : g.Valid U)
    (hr : Tendsto r V.f U.f)
    (h : ∀ {X} {p q : S.pred X} {x y}, g.rel p x → g.rel q y →
      Tendsto (fun j => dist ((f j).sp (x (r j))) ((f j).sp (y (r j))))
        V.f (𝓝 (dist p q))) :
    (g.relaySpec V r f).Valid V := by
  have bd : Bdd V R := by
    intro X
    obtain ⟨c,hc⟩ := hg.bdd X
    refine ⟨c, (hr.eventually hc).mono fun j hj => ?_⟩
    have e := (f j).rk_sp (X := X) ⊤
    rw [(f j).sp_top] at e
    exact le_trans (le_of_eq e) hj
  obtain ⟨P, ⟨Q⟩⟩ := bd.exists_ul
  let run {X} (x : ∀ i, (T i).pred X) := Q.cls (fun j => (f j).sp (x (r j)))
  have uniq {X} {p : S.pred X} {x} (hx : g.rel p x) : run (g.lift p) = run x := by
    apply Q.eq_iff.mpr
    simpa only [dist_self] using h (hg.lift_rel p) hx
  let a : S.Spec P := {
    sp p := run (g.lift p)
    rk_sp p := tendsto_nhds_unique (Q.tendsto_rk _) (by
      simp only [Spec.rk_sp]
      exact (hg.rank (hg.lift_rel p)).comp hr)
    sp_top := (uniq hg.top).trans (by simp [run])
    sp_bot := (uniq hg.bot).trans (by simp [run])
    inc k p q h := by
      have ht := hg.sup (hg.map k (hg.lift_rel p)) (hg.lift_rel q)
      rw [sup_eq_right.mpr h] at ht
      rw [uniq ht]
      unfold run
      rw [← Q.cls_map]
      exact Q.cls_le (Eventually.of_forall fun j => (f j).inc k le_sup_left)
    sp_cyl Y _ p := (uniq (hg.cyl Y (hg.lift_rel p))).trans (by simp [run])
  }
  let e := a.isoEmb (fun p q => tendsto_nhds_unique
    (Q.tendsto_dist _ _) (h (hg.lift_rel p) (hg.lift_rel q)))
  have eq : g.relaySpec V r f = Junction.into Q e := by
    apply Junction.ext
    intro X p x
    constructor
    · rintro ⟨y,hy,he⟩
      exact (Q.eq_iff.mpr he).symm.trans (uniq hy).symm
    · intro (hp : Q.cls x = _)
      exact ⟨_, hg.lift_rel p, Q.eq_iff.mp hp.symm⟩
  rw [eq]
  exact valid_into ..

end OAI.NumberTheory.Langlands.WireSys.Junction
