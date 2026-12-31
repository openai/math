module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tour.Headset

/-!
# Duets: optimal fusions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open _root_.Topology
open Filter hiding map_top map_bot map_inf map_sup

variable {t : Terrain} {R : Type} [CommRing R] {Q : Quest t R} {W : Campus t}

lemma good_prime (t : Terrain) : Nonempty t.good :=
  let ⟨p,h⟩ := (show t.good.Infinite by simpa using t.good_cofinite.infinite_compl).nonempty
  ⟨⟨p,h⟩⟩

/-- Fusion with a good pair. -/
structure Combo (D E : Desk t) (J : Desk t) where
  l : D.Push J
  r : E.Push J
  fuse : Desk.Fusion l r
  q : J.Pair
  opt : q.StrongOptimal

lemma strong_exists {D : Desk t} (h : D.Saturated) :
    ∃ q : D.Pair, q.StrongOptimal := by
  obtain ⟨_,_,w⟩ := h.horizon
  obtain ⟨q,op,_⟩ := w 0 t.L t.L_pos (by rw [sub_zero])
  exact ⟨q,op⟩

lemma combo (w : W.World) (D E : W.Kiosk) :
    ∃ J : W.Kiosk, ∃ z : Combo D.toDesk E J, Campus.Saves D J z.l ∧ Campus.Saves E J z.r := by
  obtain ⟨B,l,r,f,L,U⟩ := w.fusion D E
  obtain ⟨J,u,h,m⟩ := w.saturation B
  obtain ⟨q,op⟩ := strong_exists h
  exact ⟨J,⟨_,_,f.push u,q,op⟩,fun g => m (L g),fun g => m (U g)⟩

namespace Tour

structure Maps (a b : Tour W) where
  u (i) : (a.d i).Push (b.d i)

namespace Maps

variable {a b : Tour W} (f : a.Maps b)

def m : BoundedLatticeHom a.S b.S := ordinary.beam fun i => pb (f.u i).s

def w (p : Rolls t) : BoundedLatticeHom (a.play.wheel p) (b.play.wheel p) := ordinary.beam fun i => pb ((f.u i).w (p i))

lemma rank (x) : rk (f.m x) = rk x := Shard.rank_beam _ _

lemma read (p j x) : b.read p j (f.m x) = f.w p (a.read p j x) := by
  obtain ⟨y,rfl⟩ := ordinary.exists_rep x
  exact congrArg ordinary.see (funext fun i => ((f.u i).w_read (p i) j (y i)).symm)

abbrev send {A : Type} (x : Label a.S A) := x.push f.m

lemma rank_atom {A : Type} (x : Label a.S A) (d) :
    rk ((f.send x).atom d) = rk (x.atom d) := f.rank _

lemma receive {s : Song Q} {x : Label a.S s.A} (h : a.Track s x) :
    b.Track s (f.send x) where
  comm p j := by
    have e k : b.ear p k (f.send x) = (a.ear p k x).push (f.w p) := by
      ext; exact f.read ..
    rw [e,e]; exact (h.comm p j).push _
  play p j d c n := by
    rw [Label.push_atom,Label.push_atom,f.read,f.read,← map_inf] at n
    exact h.play p j d c fun e => n (by rw [e,map_bot])

end Maps

structure Jam (a b c : Tour W) where
  z (i) : Combo (a.d i).toDesk (b.d i) (c.d i)

lemma jam (w : W.World) (a b : Tour W) : ∃ c, Nonempty (Jam a b c) := by
  choose d z _ using fun i => combo w (a.d i) (b.d i)
  exact ⟨⟨d⟩,⟨⟨z⟩⟩⟩

lemma label_indep {L A : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (top : rk (⊤ : L) = 1) (x y : Label L A)
    (h : ∀ b c, rk (x.cell b ⊓ y.cell c) = rk (x.cell b) * rk (y.cell c)) :
    x.Comm y := by
  intro c b
  change y.cell c ⊓ x.cell b ⊔ y.cell c ⊓ x.cell bᶜ = y.cell c
  rw [inf_comm (y.cell c),inf_comm (y.cell c)]
  have g : IsCompl (x.cell b) (x.cell bᶜ) := (x.ev b).both
  refine eq_of_le_of_rk_ge (sup_le inf_le_right inf_le_right) ?_
  have t := rk_sup_add_rk_inf (x.cell b) (x.cell bᶜ)
  rw [g.sup_eq_top,g.inf_eq_bot,rk_bot,top,add_zero] at t
  have e := rk_sup_add_rk_inf (x.cell b ⊓ y.cell c) (x.cell bᶜ ⊓ y.cell c)
  rw [inf_inf_inf_comm,g.inf_eq_bot,bot_inf_eq,rk_bot,add_zero,h,h,← add_mul,
    ← t,one_mul] at e
  exact e.ge

lemma rank_read (a : Tour W) (p j x) : rk (a.read p j x) = rk x :=
  Shard.rank_beam _ _

namespace Jam

variable {a b c : Tour W} (j : Jam a b c)

def l : a.Maps c := ⟨fun i => (j.z i).l⟩
def r : b.Maps c := ⟨fun i => (j.z i).r⟩

def m : c.Session := ⟨fun i => (j.z i).q⟩
lemma best : c.Best j.m := fun i => (j.z i).opt

lemma stereo (p t u x y) :
    rk (c.read p t (j.l.m x) ⊓ c.read p u (j.r.m y)) = rk x * rk y := by
  obtain ⟨v,rfl⟩ := ordinary.exists_rep x
  obtain ⟨w,rfl⟩ := ordinary.exists_rep y
  exact tendsto_nhds_unique
    (Shard.mass_tendsto (fun i =>
      (c.d i).read (p i) t ((j.z i).l.s (v i)) ⊓
      (c.d i).read (p i) u ((j.z i).r.s (w i))))
    (((Shard.mass_tendsto v).mul (Shard.mass_tendsto w)).congr fun i =>
      ((j.z i).fuse.left.indep_read (p i) t u (v i) (w i)).symm)

lemma prod (x y) : rk (j.l.m x ⊓ j.r.m y) = rk x * rk y := by
  obtain ⟨p⟩ := good_prime t
  rw [← c.rank_read (fun _ => p) 0,map_inf,j.stereo]

variable {A : Type} (x : Label a.S A) (y : Label b.S A)

lemma pitch (p t u) :
    (c.ear p t (j.l.send x)).Comm (c.ear p u (j.r.send y)) := by
  refine label_indep Shard.rk_top _ _ (fun d e => ?_)
  simp only [ear,Maps.send,Label.push_cell,j.stereo,c.rank_read,Maps.rank]

lemma mixed : c.Mixed (j.l.send x) (j.r.send y) where
  here := by
    refine label_indep Shard.rk_top _ _ (fun d e => ?_)
    simp only [Maps.send,Label.push_cell,j.prod]
    rw [Maps.rank,Maps.rank]
  forward p t := j.pitch x y p 0 t
  reverse p t := (j.pitch x y p t 0).symm

end Jam
end Tour

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
