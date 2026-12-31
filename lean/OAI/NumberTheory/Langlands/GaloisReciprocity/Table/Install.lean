module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.InsetRun

/-!
# Pulling back cells at a horizontal segment
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open scoped Filter

variable {t : Terrain} {R : Type} [CommRing R] {Q : Quest t R} {W : Campus t}

namespace Install

variable {s : Song Q} {a : Tour W} {D : Series t} {cut : D.S}
  (i : Install a D cut)

lemma pull (x : Set s.A → D.S)
    (le : ∀ b, x b ≤ cut) (top : x ⊤ = cut) (bot : x ⊥ = ⊥)
    (sup : ∀ b c, x (b ⊔ c) = x b ⊔ x c)
    (inf : ∀ b c, x (b ⊓ c) = x b ⊓ x c)
    (comm : ∀ p j b c, let y := D.read p j (x c);
                        y ⊓ D.read p 0 (x b) ⊔ y ⊓ D.read p 0 (x bᶜ) = y)
    (read : ∀ p j b c, D.read p 0 (x {b}) ⊓ D.read p j (x {c}) ≠ ⊥ →
      ∀ᶠ k in late, Q.c (p k) j = s.k b c) :
    ∃ y, a.Track s y ∧ ∀ b, i.s.hom (y.cell b) = x b := by
  choose u g using fun b => i.full (x b) (le b)
  let y : Label a.S s.A := ⟨{
    toFun := u
    map_sup' := fun b c => i.s.inj (by rw [map_sup,g,g,g,sup])
    map_inf' := fun b c => i.s.inj (by rw [map_inf,g,g,g,inf])
    map_top' := i.s.inj (by rw [g,top,i.top])
    map_bot' := i.s.inj (by rw [g,bot,i.s.bot]) }⟩
  refine ⟨y,⟨?_,?_⟩,g⟩
  · intro p j c b
    change a.read p j (u c) ⊓ a.read p 0 (u b) ⊔
      a.read p j (u c) ⊓ a.read p 0 (u bᶜ) = a.read p j (u c)
    apply (i.w p).inj
    simp only [map_sup,map_inf,i.read,g]
    exact comm p j b c
  · intro p j b c n
    refine read p j b c (fun e => n ((i.w p).inj ?_))
    rw [map_inf,(i.w p).bot,i.read,i.read]
    change D.read p 0 (i.s.hom (u _)) ⊓ D.read p j (i.s.hom (u _)) = _
    rw [g,g,e]

end Install

namespace Label

variable {L A : Type} [Lattice L] [BoundedOrder L] [IsModularLattice L]
  {x y : Label L A}

lemma Comm.meet_split (g : x.Comm y) {v} (h : x.Splits v) (b c) :
    (v ⊓ y.cell c) ⊓ (v ⊓ x.cell b) ⊔ (v ⊓ y.cell c) ⊓ (v ⊓ x.cell bᶜ) =
      v ⊓ y.cell c := by
  have e z : v ⊓ y.cell c ⊓ (v ⊓ z) = v ⊓ y.cell c ⊓ z := by
    rw [← inf_assoc,inf_eq_left.mpr inf_le_left]
  rw [e,e]
  exact h.inf (g c) b

end Label

namespace Tour

variable {s : Song Q} {b : Tour W}

def Flat (b : Tour W) (x : b.S) : Prop := ∃ y, b.hs y = x

lemma Flat.read {x : b.S} (g : b.Flat x) (p j) : b.read p j x = b.read p 0 x := by
  obtain ⟨y,rfl⟩ := g
  exact b.read_hs ..

lemma Track.restrict {x : Label b.S s.A} (h : b.Track s x) (w : W.World)
    {v} (n : v ≠ ⊥) (f : b.Flat v) (k : x.Splits v) :
    ∃ a : Tour W, ∃ y, a.Track s y ∧
      ∀ d, rk (v ⊓ x.atom d) = rk v * rk (y.atom d) := by
  obtain ⟨a,⟨i⟩⟩ := b.install ordinary w v (Shard.modest _) n f
  change Install a b.play v at i
  have p := i.pull (s:=s) (fun c => v ⊓ x.cell c) (fun _ => inf_le_left)
    (by rw [map_top,inf_top_eq]) (by rw [map_bot,inf_bot_eq]) k.distrib (by
      intro u g; rw [map_inf]; exact ((inf_inf_inf_comm ..).trans
        (by rw [inf_idem])).symm)

  obtain ⟨y,hy,e⟩ := p (by
      intro q j d c
      simp only [map_inf]
      rw [f.read q j]
      exact (h.comm q j).meet_split (k.push _) d c) (by
      intro q j d c m
      simp only [map_inf] at m
      exact h.play q j d c (ne_bot_of_le_ne_bot m (inf_le_inf inf_le_right inf_le_right)))
  refine ⟨a,y,hy,fun d => ?_⟩
  rw [Label.atom,← e]
  exact (i.weighs _).mass_eq

end Tour

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
