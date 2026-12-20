/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.WFlags.Buffered
public import OAI.NumberTheory.RankCircuits.WFlags.Lift

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
variable {s : Grain G}

namespace NSA.Grain

/-- Grain crisp at g: every cell has non-tiny mass. -/
structure Crisp (s : Grain G) (g : Scale) : Prop where
  le : g ≤ G
  lo : g.Mod s.lo
  hi : g.Mod s.hi
  floor : ∃ d : G.R, 0 < d ∧ ¬g.Tiny d ∧ s.MassFloor d

lemma HasMesh.crisp {a b d e} (h : s.HasMesh a b d e)
    (le : g ≤ G) (l : g.Mod a) (r : g.Mod b)
    (p : 0 < d) (q : g.Mod d) (w : ¬g.Tiny d) : s.Crisp g :=
  ⟨le, h.lo.symm ▸ l, h.hi.symm ▸ r, G.res d, by rtrop, by rtrop, h.massFloor⟩

end NSA.Grain

/-- Fee profile controlled from above. -/
structure Ceiling (g : Scale) (f : V.Sub → G.R) : Prop where
  le : g ≤ G
  legal_f : Legal f
  top : g.Mod (f ⊤)
  bot : g.Mod (f ⊥)
  roof : ∃ c : G.R, g.Mod c ∧ ∀ u, f u ≤ c

namespace Ceiling

variable {f : V.Sub → G.R} (h : Ceiling g f)
include h

lemma mod_pos (u) : g.Mod (max (f u) 0 : G.R) := by
  obtain ⟨c,m,b⟩ := h.roof
  rtrop only [h.le,m,b u]

lemma mod_lift_pos {F : V.Flag} (hf : F.Fits g) :
    g.Mod (max (F.lift f) 0 : G.R) := by
  obtain ⟨c,m,b⟩ := h.roof
  have lf : Legal f := h.legal_f
  have hg := h.le
  obtain ⟨r,p,mr,w⟩ := hf.bound
  have e : -r ≤ r := by trop
  have bound : lineInt (-r) r (fun x => f (F.cut x)) ≤
      (G.res r - G.res (-r)) * c := by
    rw [←lineInt_const (ma := by trop) (mb := by trop) e]
    layer x; split
    · exact b _
    · exact le_rfl
  rw [Flag.Within.lift w e f]
  rtrop only [bound,h.top,h.bot,hg,m,mr]

lemma crisp_cut {F : V.Flag} (o : F.On s) (cr : s.Crisp g)
    (cost : g.Mod (F.lift f)) (x) : g.Mod (f (F.cut x)) := by
  rcases s.cases x with l|r|⟨i,hi⟩
  · rw [o.low l]; exact h.top
  · rw [o.high r]; exact h.bot
  have lf : Legal f := h.legal_f
  obtain ⟨c,m,b⟩ := h.roof
  obtain ⟨d,p,v,w⟩ := cr.floor
  have k := o.mass_le_lift w (fun u => -f u) (-c)
    (fun _ _ => neg_le_neg (b _)) hi.inside
  rw [Flag.lift_neg _ _] at k
  rtrop only [k,cost,p,v,h.top,h.bot,m,b (F.cut x),cr.le,cr.lo,cr.hi]

end Ceiling

namespace HX.Obj.Flag.Buffered

variable {F : V.Flag} {f : V.Sub → G.R} {d : ℝˢ} {w : G.R} {p : s.Pick}
variable (b : F.Buffered f d w p)
include b

lemma lift_margin (e : g ≤ G) (m : g.Mod V.dim)
    (tiny : g.Tiny (w * G.res d : G.R)) :
    F.lift f ≤ₐ[G.res g.v] (F.round p).lift f := by
  have h := b.lift
  rw [← mul_assoc] at h
  rtrop only [h,e,m,tiny]

lemma round_mod (h : Ceiling g f) (cr : s.Crisp g) (cost : g.Mod (F.lift f))
    (m : g.Mod V.dim) (tiny : g.Tiny (w * G.res d : G.R)) :
    g.Mod ((F.round p).lift f) := by
  have r := h.mod_lift_pos ((F.round_on p).within.fits cr.lo cr.hi)
  rtrop only [h.le,cost,r,b.lift_margin h.le m tiny]

/-- Cuts of the rounded flag are simultaneously stable under all maps with
small enough integrated leak. -/
lemma stable (h : Ceiling g f) (cr : s.Crisp g) (cost : g.Mod (F.lift f))
    {k : Scale} (up : g ≤ k) (m : k.Mod V.dim)
    (buf : k.Mod (w * G.res d : G.R))
    (large : ¬ k.Mod w) (pos : 0 < G.res d)
    (u : V ⟶ₕ V) (leak : k.Tiny (F.leak u F / G.res d : G.R)) (x) :
    k.Tiny ((u.image ((F.round p).cut x)).leak ((F.round p).cut x)) := by
  have o := F.round_on p
  rcases s.cases x with l|r|⟨i,hi⟩
  · rw [o.low l]; simp; rtrop
  · rw [o.high r]; simp; rtrop
  rw [o.cell hi]
  have r := h.mod_lift_pos (o.within.fits cr.lo cr.hi)
  obtain ⟨_,pd,ld,base⟩ := cr.floor
  have k1 := b.sample i
  rw [←mul_assoc w] at k1
  have t : k.Tiny (F.bulge d (p.sample i)) := by
    rtrop only [up,r,cost,k1,m,buf,pd,ld,base i,large,b.w_nonneg,
      F.bulge_nonneg b.nonneg (p.sample i)]
  rtrop only [t,b.round_leak u i pos,leak,Sub.leak_nonneg
    (u.image ((F.round p).cut (s.right i))) ((F.round p).cut (s.right i))]

end HX.Obj.Flag.Buffered
end OAI.NumberTheory.RankCircuits
