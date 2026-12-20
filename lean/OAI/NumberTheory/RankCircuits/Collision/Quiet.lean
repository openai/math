/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Hears
public import OAI.NumberTheory.RankCircuits.Flags.Extract
public import OAI.NumberTheory.RankCircuits.Assembly.Nudge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


variable {G g f : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
open Flag

lemma exists_quiet (fg : f < g) (gg : g ≤ G) (dim : f.Mod V.dim) (X : V.Flag) :
    ∃ Y : V.Flag, Y.Nudged X g.v⁻¹ ∧
      ∀ i, Hears g X i X → ∀ t, f.Tiny ((i.image (Y.cut t)).leak (Y.cut t)) := by
  let d := g.v⁻¹
  let e := g.v⁻¹ * d
  have dd : d = g.v⁻¹ := rfl
  have ee : e = g.v⁻¹ * d := rfl
  have md : G.Mod d := by trop
  have me : G.Mod e := by trop
  let X' := X.shift e me

  obtain ⟨r,hx,hx'⟩ := X.common X'
  have l := r.lo_le_hi
  have : ∃ s : Grain G, s.HasMesh r.lo (r.hi+1) (d/2) d := by
    rw [show d/2 = min ((r.hi+1)-r.lo) (d/2) by trop]
    exact ⟨Grain.mesh G _ _ _ (by trop) (by trop), Grain.mesh_spec⟩
  obtain ⟨s,m⟩ := this
  have h : X.Within s.lo s.hi := by
    rw [m.lo,m.hi]; exact hx.within.mono le_rfl (by trop only)
  have h' : X'.Within s.lo s.hi := by
    rw [m.lo,m.hi]; exact hx'.within.mono le_rfl (by trop only)
  obtain ⟨p,a⟩ := s.exists_pick (fun t => (X'.cut t).leak (X.cut t))
    (s ∪ r) Grain.subset_union_left
    (fun _ _ ht => congrArg₂ Sub.leak ((hx'.mono Grain.subset_union_right).ceil ht)
      ((hx.mono Grain.subset_union_right).ceil ht))
  obtain ⟨left,right⟩ := h.round_bounds p m.fine
  refine ⟨X.round p, Nudged.of_bracket left right, ?_⟩
  intro i hi t
  rcases s.cases t with ht|ht|⟨j,hj⟩
  · rw [(X.round_on p).low ht]; simp; rtrop only
  · rw [(X.round_on p).high ht]; simp; rtrop only
  have gap :=
    ((X'.round_on p).mass_le_over (X.round_on p) m.massFloor t).trans
      ((h'.round_cross_le p h Sub.leak a).trans
        (show X'.over X ≤ max (G.res e) 0 * V.dim from
          over_le_of_le_shift le_rfl))

  rw [X'.round_cell p hj,X.round_cell p hj,cut_shift] at gap
  rw [X.round_cell p hj]
  let u := p.sample j
  have mu : G.Mod u := by unfold u; trop only
  let A := i.image (X.cut u)
  have span := X.cut_le_leak i X (u-e) u
  rw [show G.res u - G.res (u-e) = G.res e by rtrop only [mu,me]] at span
  change G.res (d/2) * (X.cut (u-e)).leak (X.cut u) ≤ _ at gap
  rtrop +zetaDelta only [fg,gg,dim,gap,span,hi,dd,ee,A.leak_triangle (X.cut (u-e)) (X.cut u),
    A.leak_nonneg (X.cut u)]

end OAI.NumberTheory.RankCircuits.Collision
