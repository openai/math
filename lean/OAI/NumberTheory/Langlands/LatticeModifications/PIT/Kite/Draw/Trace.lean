module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.Draw.Drawing
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.OneMark
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.Draw.Corners
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Haul.OneArc
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WindingsDraft
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pier
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StillJoin
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Respool
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Marks

/-! Trace of a kite. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.Draw

open Supply Filter Haul Sack Spoke
open scoped Topology

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}

private theorem uses_seq {U} {x y z} {r} {f : Tape M x y} {g : Tape M y z}
    (u : f.Uses U r) (v : g.Uses U r) :
    Tape.Uses (fun i => (f.val i).seq (g.val i)) U r := by
  filter_upwards [u,v] with i h k j l
  have c := Guard.coherent_ofRegion (i := i) r
  dsimp only [Tape.val]
  rw [Mat.seq_at]
  exact c.sum _ _ fun q _ => c.seq (h j q) (k q l) _

private theorem neutral_seq (hp : Aboard s p)
    {x y z} (f : Tape M x y) (g : Tape M y z) {d}
    (u : (f.wr d).Neutral s p) (v : (g.wr d).Neutral s p) :
    (Tape.wr (fun i => (f.val i).seq (g.val i)) d).Neutral s p := by
  rw [Tape.neutral_damage] at u v ⊢
  have k := u.add v
  rw [add_zero] at k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds k
    (fun _ => Lamp.damage_nonneg ..) (fun i => ?_)
  dsimp only [Tape.val,Tape.wr]
  rw [Mat.wr_seq,Machine.fire_seq]
  exact (hp.furnished i).damage_seq ..

variable {b : I → Bank} {a : Stamp M} {t : ℝ}
  {w : I → Qty} {d : Batch M.N} {x : Qty}

private theorem payload (hd : Freight s w d) (hx : 0 ≤ x) (n : Near s w x) :
    ∃ R, 0 ≤ R ∧ ∀ᶠ i in s.U.f, ∀ j, Box s.F (s.K i) R (word ((d i).term j)) := by
  obtain ⟨q,l⟩ := n.bounded
  refine ⟨max (q : ℝ) 0,le_max_right _ _,?_⟩
  filter_upwards [l,n.current,n.le,hd.allowed.valid,hd.allowed.fits,hd.term] with i l c h v f k j
  have sub := d.subset_use i j
  exact ⟨sub.trans v,f.mono sub,(k j).2.symm ▸ c,(k j).2.symm ▸ hx.trans h,
    fun _ => by rw [Tokens.widthR,(k j).2]; exact le_max_of_le_left (Rat.cast_le.mpr (l _))⟩

private theorem clean (u : Spoke s b a t) (hp : Aboard s p)
    {f : Tape M (shadow s b a).box (edge b a).box}
    (k : ∀ᶠ i in s.U.f, (a.mark i).slots ≠ ∅ ∧
      Splice.Clean M i (b i).word (tab (b i) (a.mark i))
        ((b i).copies (s.s i) (a.mark i)) (front b a i) (a.aux i) (f.val i))
    (hd : Freight s w d) (e : Ahead s b a d.use) (hx : 0 ≤ x) (n : Near s w x) :
    Thin s p (fun i => ((f.wr d).map p i).ker.obj) := by
  have ne : s.F.Nonempty := by
    by_contra l
    obtain ⟨_,m,q⟩ := (u.ticket.mark.and k).exists
    exact q.1 (m.1.trans (slots_blank l))
  obtain ⟨R,r,boxes⟩ := payload hd hx n
  obtain ⟨_,pos⟩ := hp.positive
  have units := tendsto_bounded hp.bound (.of_forall fun i => (hp.furnished i).unit_pos.le)
  obtain ⟨z,bound⟩ := bounded_above ((units.mul u.ticket.tends).mul hd.tends)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hz : 0 < max z 1 := lt_max_of_lt_right zero_lt_one
  let δ := (ε/2)/(max z 1)
  have hδ : 0 < δ := div_pos (half_pos he) hz
  obtain ⟨_,_,m,c⟩ := pos.checks R _ _ hδ zero_lt_one
  filter_upwards [c,u.size ne m,bound,u.test r,u.fits,boxes,k,e.1,e.2,hd.term]
    with i check size bound test fits box ok l r term
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Lamp.ν_nonneg ..)]
  refine lt_of_le_of_lt (ok.2 _ (hp.full i) (δ * (s.s i).unit (a.mark i)) (d i) (fun j => ?_)) ?_
  · have sub := d.subset_use i j
    have dis := (r.union_right l).disjoint.mono_left sub
    exact ⟨(term j).1,dis.symm,check.bank (box j) test (face_plain _ _) dis ne _ fits
      (l.mono sub (by rfl)) size _ (.inl rfl)⟩
  · calc
      _ = δ * ((p i).unit * a.scale s i * weight M d i) := by
        dsimp only [Stamp.scale,Station.unit]
        change _ * weight M d i = _
        ring
      _ ≤ δ * max z 1 := mul_le_mul_of_nonneg_left (le_max_of_le_left bound) hδ.le
      _ = _ := div_mul_cancel₀ _ hz.ne'
      _ < ε := half_lt_self he

variable [TowKit] {Z : ∀ i, Fin (b i).n → M.N i}
  {r : Region M} {F : (I → Tokens) → Prop}

private theorem stretch
    (l : ∀ i, Arm _ (M.R i) (b i) (a.mark i) (s.s i) (a.aux i) (Z i))
    (pad : 0 ≤ s.pad)
    (u : Spoke s b a t) (c : (center b Z).Sailed s 0 t)
    (g : Basin s F) (h : ∀ Y, F Y → Ahead s b a Y)
    (v : ∀ᶠ i in s.U.f, (l i).Valid M i (r i)) :
    Tape.Uses (a := a.batch) (b := (edge b a).box) (fun i => (l i).rim) s.U r ∧
    Tape.Uses (a := (center b Z).box) (b := (edge b a).box) (fun i => (l i).bar) s.U r ∧
    Arc s F a.sack (edge b a) (fun i => (l i).rim) ∧
    Arc s F (center b Z) (edge b a) (fun i => (l i).bar) := by
  have k := u.edge_sailed pad
  let f : Tape M (center b Z).box (shadow s b a).box := fun i => (l i).post
  let q : Tape M (shadow s b a).box (edge b a).box := fun i => (l i).row
  refine ⟨v.mono (fun _ z => z.rim.1),
    uses_seq (f := f) (g := q) (v.mono fun _ z => z.post.1) (v.mono fun _ z => z.row.1),
    ⟨g,fun y => (h _ y).stamp,fun y => (h _ y).edge,?_⟩,
    ⟨g,fun y => (h _ y).center,fun y => (h _ y).edge,?_⟩⟩
  · intro _ hp _ _ d y
    exact (Arc.moments (a := a.sack) (b := edge b a)
      (f := fun i => (l i).rim) (TowKit.glide s M)
      uniform_mono uniform_mono (u.ticket.moment pad)
      (k.moment uniform_mono u.ticket.mark) (.refl ..) (.of_forall fun _ => le_rfl)
      (v.mono fun _ z => z.rim.2)).carries hp d ⟨(h _ y).stamp,(h _ y).edge⟩
  · intro _ hp w _ d y _ white n _
    have e := h _ y
    have s' := (u.shadow_sailed hp).wr d e.shadow n
    have m := (c.wr d e.center n).level s' white.nonneg (Abuts.refl ..) hp.toFoundation
    have o := s'.level (k.wr d e.edge n) white.nonneg (Abuts.refl ..) hp.toFoundation
    have good := fun i => (hp.furnished i).toGood
    apply neutral_seq hp f q
    · exact m.split good (v.mono fun _ z => z.post.2.wr _)
    · rcases Ultrafilter.eventually_or.mp (v.mono fun _ z => z.row.2) with a|a
      · exact o.split good (a.mono fun _ z => z.wr _)
      · change Near s (0+w) _ at n
        rw [zero_add] at n
        exact o.neutral good (.inl (clean u hp a d e white.nonneg n))

public theorem has_trace : Trace where
  range := by
    intro I M s p a c t r d hp ha hc h k v
    let b := reserve s a c
    obtain ⟨u,w⟩ := spokes hp.stock ha hc h k
    have m := center_sailed (Z := fun i => (d i).aux) u w hp.pad (v.mono fun _ z => z.rank)
    have g := u.ahead.inter w.ahead
    obtain ⟨a1,a2,a3,a4⟩ := stretch (r := r) (fun i => (d i).left)
      hp.pad u m g (fun _ => And.left) (v.mono fun _ z => z.left)
    obtain ⟨b1,b2,b3,b4⟩ := stretch (r := r) (fun i => (d i).right)
      hp.pad w m g (fun _ => And.right) (v.mono fun _ z => z.right)
    refine ⟨_,⟨fun i => (b i).mark,(edge b a).mark,(edge b c).mark⟩,⟨a1,a2,b1,b2⟩,?_,m,
      u.edge_sailed hp.pad,w.edge_sailed hp.pad,a3,b3,a4,b4⟩
    intro Y x y z
    have f := before_reserve x y z
    exact ⟨⟨f,x⟩,f,y⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.Draw
