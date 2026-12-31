module

public import OAI.NumberTheory.Langlands.WireSys.Crystal

/-!
# Families of specialization crossings on branches

For the P45 transport seams. Criterion (`Fuze.Triangle`) checking compatibility
of *branches* of specializations with composition of branches.
It suffices that the two specializations approach each other on the
big angle space — the cuts passed along a junction need not have been
the canonical choices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys
open Filter
open scoped Topology

universe u
variable {C : Ac.{u}} [Tensor C]
  {I J K : Type} {U : UFrame I} {V : UFrame J} {W : UFrame K}
  {X : I → WireSys C} {Y : J → WireSys C} {Z : K → WireSys C}

section
variable {S : WireSys C} {p q : ∀ i, S.Spec (X i)}

theorem crystal_near (H : ∀ A (x : S.pred A),
    (facet U p).rel x (fun i => (q i).sp x)) :
    Crystal U p ↔ Crystal U q := by
  change ∀ A x, Tendsto _ _ _ at H
  refine forall_congr' fun A => forall_congr' fun x => forall_congr' fun y => ?_
  have h : Tendsto (fun i => dist (dist ((p i).sp x) ((p i).sp y))
      (dist ((q i).sp x) ((q i).sp y))) U.f (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_dist_dist_le ..) ?_
    simpa using (H A x).add (H A y)
  exact ⟨fun z => z.congr_dist h, fun z => z.congr_dist (h.congr fun _ => dist_comm ..)⟩

theorem crystal_reindex_iff {e : J → I} (he : Tendsto e V.f U.f) :
    Crystal V (fun j => p (e j)) ↔ Crystal U p := by
  let r : V.Reindex U := ⟨e, he⟩
  refine forall_congr' fun A => forall_congr' fun x => forall_congr' fun y => ?_
  rw [← r.map_eq]
  symm
  exact tendsto_map'_iff

end

abbrev Fuze (X : I → WireSys C) (Y : J → WireSys C) := ∀ i j, (X i).Spec (Y j)

namespace Fuze

abbrev drop (f : Fuze X Y) (b : U.Branch V) (i : I) := facet (b.over i) (f i)

/-- Pointwise noncollapse, on the branches. -/
def Real (f : Fuze X Y) (b : U.Branch V) : Prop :=
  ∀ᶠ i in U.f, Crystal (b.over i) (f i)

theorem real_emb (e : ∀ i j, (X i).Emb (Y j)) (b : U.Branch V) :
    Real (fun i j => (e i j).spec) b :=
  .of_forall fun i => crystal_emb _ (e i)

def Triangle (b : U.Branch V) (c : V.Branch W)
    (f : Fuze X Y) (g : Fuze Y Z) (h : Fuze X Z) : Prop :=
  ∀ᶠ i in U.f, ∀ A x, (h.drop (b.trans c) i).rel (X := A) x
    (fun k => (g (c.base k) k).sp ((f i _).sp x))

variable {b : U.Branch V} {c : V.Branch W}
  {f : Fuze X Y} {g : Fuze Y Z} {h : Fuze X Z}

theorem Triangle.law (H : Triangle b c f g h) :
    ∀ᶠ i in U.f, ∀ A (x : (X i).pred A) y z,
      (f.drop b i).rel x y →
      (∀ᶠ j in (b.over i).f, (g.drop c j).rel (y j) z) →
      (h.drop (b.trans c) i).rel x z := by
  filter_upwards [H] with i hi A x y z hx hy
  exact facet_trans (hi A x) (facet_branch (c.intoAfter (b.over i)) hx hy)

/-- Exact composition on the total frame suffices. -/
theorem Triangle.of_exact
    (H : ∀ᶠ k in W.f, ∀ A (x : (X (b.base (c.base k))).pred A),
      (h _ k).sp x = (g (c.base k) k).sp ((f _ _).sp x)) :
    Triangle b c f g h := by
  have e : ∀ᶠ i in U.f, ∀ᶠ k in ((b.trans c).over i).f, ∀ A (x : (X i).pred A),
      (h i k).sp x = (g (c.base k) k).sp ((f i _).sp x) :=
    (b.trans c).assemble.mp H
  filter_upwards [e] with i hi A x
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [hi] with k hk
  exact (dist_eq_zero.mpr (hk A x)).symm

variable {I' J' : Type} {U' : UFrame I'} {V' : UFrame J'}

/-- Compatibility with change of indices. -/
structure Twin (b : U.Branch V) (c : U'.Branch V') (d : I' → I) (e : J' → J)
    (f : Fuze X Y) (g : Fuze (X ∘ d) (Y ∘ e)) : Prop where
  bridges : b.Bridges c d e
  near : ∀ᶠ i in U'.f, ∀ A (x : (X (d i)).pred A),
    (g.drop c i).rel x (fun j => (f (d i) (e j)).sp x)

variable {d : I' → I} {e : J' → J} {a : U'.Branch V'} {p : Fuze (X ∘ d) (Y ∘ e)}

theorem Twin.law (H : Twin b a d e f p) :
    ∀ᶠ i in U'.f, ∀ A (x : (X (d i)).pred A) y,
      (f.drop b (d i)).rel x y → (p.drop a i).rel x (fun j => y (e j)) := by
  filter_upwards [H.near] with i hi A x y hx
  exact facet_trans (hi A x) (facet_reindex hx (H.bridges.traces i))

theorem Twin.of_exact (bridges : b.Bridges a d e)
    (H : ∀ᶠ j in V'.f, ∀ A (x : (X (d (a.base j))).pred A),
      (p (a.base j) j).sp x = (f _ _).sp x) :
    Twin b a d e f p := by
  refine ⟨bridges, ?_⟩
  have h : ∀ᶠ i in U'.f, ∀ᶠ j in (a.over i).f, ∀ A (x : (X (d i)).pred A),
      (p i j).sp x = (f _ _).sp x := a.assemble.mp H
  filter_upwards [h] with i hi A x
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [hi] with j hj
  exact (dist_eq_zero.mpr (hj A x)).symm

theorem Triangle.real (H : Triangle b c f g h)
    (hf : f.Real b) (hg : g.Real c) : h.Real (b.trans c) := by
  filter_upwards [H, hf, b.eventually_iff.mp hg] with i hi h₁ h₂
  exact (crystal_near (q := fun k => (g (c.base k) k).comp (f i _)) hi).mpr
    (Crystal.branch (c.intoAfter (b.over i)) h₁ h₂)

theorem Twin.real_iff (H : Twin b a d e f p) :
    p.Real a ↔ ∀ᶠ i in U'.f, Crystal (b.over (d i)) (f (d i)) :=
  eventually_congr (H.near.mono fun i hi =>
    (crystal_near hi).trans (crystal_reindex_iff (H.bridges.traces i)))

theorem Twin.real (H : Twin b a d e f p)
    (hd : Tendsto d U'.f U.f) (hf : f.Real b) : p.Real a :=
  H.real_iff.mpr (hd.eventually hf)

end Fuze
end OAI.NumberTheory.Langlands.WireSys
