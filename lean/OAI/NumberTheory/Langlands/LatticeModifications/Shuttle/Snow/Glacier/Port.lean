module
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow.Glacier.SnowCrop
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow.Manifest

/-!
# Ports along a winter schedule
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow

open Supply Filter


open PIT Quilt
open scoped Ac

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
variable {A : Face} {q : ℤ} {r : Run A q} {n : ℕ}

namespace Glacier
variable (g : Glacier H r)

/-- Prefix, and amount of width made available at this port. -/
structure Port where
  P : I → Tokens
  incl : Inside H.st P g.Z
  u : A → ℚ
  width : ∀ᶠ i in H.st.U.f, (P i).width = A.extend u
  high : r.floor ≤ u

def port (n : ℕ) : g.Port where
  P := g.T n
  incl := g.sched.subset n
  u := r.center n
  width := g.sched.width n
  high _ := (r.floor_lt n _).le

def midport (d : Gap r n) (k : ℕ) : g.Port where
  P := (g.draw d k).P
  incl := Inside.trans ((g.draw d k).ok.mono fun _ b => b.top) (g.sched.subset _)
  u := mid d
  width := (g.draw d k).ok.mono fun _ b => b.width
  high i := (r.floor_lt n i).le.trans
    ((A.extend_val ..).symm.trans_le ((z_min d i).trans_eq (A.extend_val ..)))

lemma usage : Usage H.st.U H.st.K H.st.F H.roles g.Z := by
  refine { g.sched.usage with fits := ?_ }
  filter_upwards [g.sched.usage.fits] with i h
  exact h.enlarge g.sub

lemma patch : Patch H.st g.Z := ⟨g.usage.toAllowed,g.usage.spare⟩

variable {g}

lemma strip {X Y : Tokens} (e : Y ⊆ X) : deg (X \ Y) + deg Y = deg X :=
  (deg_union Finset.sdiff_disjoint).symm.trans
    (congrArg deg (Finset.sdiff_union_of_subset e))

lemma pack {x : Grain M.N} (a : H.Grown x) :
    Cargo H.st (slot M x) x.w 0 x.width := by
  obtain ⟨R,b⟩ := a.bound
  refine ⟨⟨_,_,⟨⟨a.usage.toAllowed,a.usage.spare⟩,?_⟩,a.width,le_rfl⟩,R,?_⟩
  · exact .of_forall fun i _ => ⟨_,le_rfl,add_zero _,rfl⟩
  · filter_upwards [b] with i h
    -- weight
    rw [Pi.one_apply,mul_one]
    exact (weight_word ..).trans_le h

namespace Port
variable (p : g.Port)

abbrev span := A.extend p.u
lemma supports : H.st.F.supports p.span :=
  fun _ h => A.supports_extend _ _ (fun k => h (g.sub k))

/-- Unspent. -/
def slack (i : I) := g.Z i \ p.P i
lemma sub : Inside H.st p.slack g.Z := .of_forall fun _ => Finset.sdiff_subset

lemma owed : ∀ᶠ i in H.st.U.f, (p.slack i).width = -p.span := by
  filter_upwards [p.incl,g.sched.width_zero,p.width] with i h b w
  rw [slack,Tokens.width_sdiff h,b,w,zero_sub]

abbrev debt := dues p.slack

/-- Exposed grain. -/
def cut (x : Grain M.N) : Grain M.N :=
  ⟨fun i => x.w i \ p.slack i, x.width + p.span, x.aux⟩

structure Carries (x : Grain M.N) : Prop where
  wide : g.wide x
  sub : Inside H.st p.slack x.w
  white : H.st.F.White (p.cut x).width

lemma seed {x} (a : g.s.inv x) : p.Carries x :=
  ⟨.inl a,p.sub.trans ((g.full.layers x a).mono fun _ => And.left),
    g.white_seed a _ p.high⟩

variable {x : Grain M.N}

lemma cut_small : Inside H.st (p.cut x).w x.w :=
  .of_forall fun _ => Finset.sdiff_subset

lemma slack_cut : Apart H.st p.slack (p.cut x).w :=
  .of_forall fun _ => Finset.disjoint_sdiff

lemma Carries.grown (a : p.Carries x) : H.Grown (p.cut x) := by
  have e := g.good x a.wide
  refine ⟨e.usage.mono p.cut_small,
    (e.width.add (.const p.supports)).congr ?_,e.bound⟩
  filter_upwards [a.sub,p.owed] with i s w
  exact ((Tokens.width_sdiff s).trans (by rw [w,sub_neg_eq_add])).symm

lemma Carries.pack (a : p.Carries x) :
    Cargo H.st (slot M x) (p.cut x).w p.debt 0 := by
  have e := a.grown p
  refine ⟨⟨_,_,⟨⟨e.usage.toAllowed,e.usage.spare⟩,?_⟩,e.width,a.white.nonneg⟩,
    (Glacier.pack (g.good x a.wide)).mass⟩
  filter_upwards [a.sub] with i s j
  exact ⟨_,le_rfl,strip s,rfl⟩

lemma basin (a : g.wide x) :
    Inside H.st (p.cut x).w (cup g.G p.P) := by
  have he : Inside H.st x.w (cup g.G g.Z) := by
    rcases a with b|⟨n,d,_,j,rfl⟩
    · exact (g.full.layers x b).mono (fun _ => And.right)
    · exact .of_forall fun _ => Finset.sdiff_subset.trans Finset.subset_union_right
  filter_upwards [he] with i e t h
  obtain ⟨f,n⟩ := Finset.mem_sdiff.mp h
  rcases Finset.mem_union.mp (e f) with u|u
  · exact Finset.subset_union_left u
  · exact Finset.subset_union_right (by_contra fun v => n (Finset.mem_sdiff.mpr ⟨u,v⟩))

end Port

variable (g)

lemma earlier {j} {x} (a : g.Cell j x) (h : j < n) :
    (g.port n).Carries x := by
  refine ⟨.inr ⟨_,a⟩,?_,?_⟩
  · obtain ⟨d,_,i,rfl⟩ := a
    filter_upwards [g.sched.mono h,g.slip_le d i] with _ b c
    exact Finset.sdiff_subset_sdiff le_rfl (c.trans b)
  · obtain ⟨d,_,i,rfl⟩ := a
    exact g.white_chip d i (r.center n)
      (fun k => (mid_lt d k).trans_le (r.center_mono h k))

end Glacier
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow
