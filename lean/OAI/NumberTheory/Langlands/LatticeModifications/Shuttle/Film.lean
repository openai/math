module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Glass

/-!
# Comparison of two cuts on increasing regions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open CategoryTheory DG

open CategoryTheory.Functor

variable {V C W : Type} [Category.{0} V] [Category.{0} C] [Category.{0} W]
variable {F : V ⥤ C} {R : W ⥤ C}
variable {Y A K : ℕ ⥤ W} {i : A ⟶ Y} {k : K ⟶ Y}

/--
Alternative presentation of the problem of factoring through i:

* An auxiliary cut `H` of `Y`, with a different cutoff from `A`.
* The test map `k` lifts through this alternative cut — at least
  from a model `X`, via a comparison map β.
-/
structure Film (F : V ⥤ C) (R : W ⥤ C) (i : A ⟶ Y) (k : K ⟶ Y) where
  H : ℕ ⥤ V
  B : ℕ ⥤ V
  U : ℕ ⥤ V
  u : H ⟶ U
  v : B ⟶ U
  cash : U ⋙ F ≅ Y ⋙ R
  ticket : B ⋙ F ≅ A ⋙ R
  leg : whiskerRight v F ≫ cash.hom = ticket.hom ≫ whiskerRight i R
  X : ℕ ⥤ C
  x : X ⟶ H ⋙ F
  β : X ⟶ K ⋙ R
  comm : x ≫ whiskerRight u F ≫ cash.hom = β ≫ whiskerRight k R

namespace Film

variable (p : Film F R i k) (g : Glass F) (s : ℕ)

-- Normalize pointwise naturality.
def cashAt : F.obj (p.U.obj s) ≅ R.obj (Y.obj s) := p.cash.app s
def ticketAt : F.obj (p.B.obj s) ≅ R.obj (A.obj s) := p.ticket.app s
def stamp : p.X.obj s ⟶ F.obj (p.H.obj s) := p.x.app s
def bet : p.X.obj s ⟶ R.obj (K.obj s) := p.β.app s

lemma legAt :
    F.map (p.v.app s) ≫ (p.cashAt s).hom = (p.ticketAt s).hom ≫ R.map (i.app s) :=
  NatTrans.congr_app p.leg s

lemma commAt :
    p.stamp s ≫ F.map (p.u.app s) ≫ (p.cashAt s).hom = p.bet s ≫ R.map (k.app s) :=
  NatTrans.congr_app p.comm s

section

variable {s t : ℕ}

lemma stamp_nat (a : s ⟶ t) :
    p.X.map a ≫ p.stamp t = p.stamp s ≫ F.map (p.H.map a) := p.x.naturality a

lemma bet_nat (a : s ⟶ t) :
    p.X.map a ≫ p.bet t = p.bet s ≫ R.map (K.map a) := p.β.naturality a

lemma ticket_nat (a : s ⟶ t) :
    F.map (p.B.map a) ≫ (p.ticketAt t).hom = (p.ticketAt s).hom ≫ R.map (A.map a) :=
  p.ticket.hom.naturality a

end

def Clear : Prop :=
  ∀ Z : W, Function.Bijective
    (fun f : K.obj s ⟶ Z => g.right.map (p.bet s) ≫ g.right.map (R.map f))

def Focus : Prop :=
  ∀ t, s ≤ t → Function.Bijective (fun m : g.left.obj (p.H.obj s) ⟶ g.left.obj (p.B.obj t) =>
    m ≫ g.left.map (p.v.app t))

def Seen (f : K.obj s ⟶ A.obj s) : Prop :=
  ∃ m : g.left.obj (p.H.obj s) ⟶ g.left.obj (p.B.obj s),
    m ≫ g.left.map (p.v.app s) = g.left.map (p.u.app s) ∧
    g.right.map (p.bet s) ≫ g.right.map (R.map f) =
      g.right.map (p.stamp s) ≫ g.apply m ≫ g.right.map (p.ticketAt s).hom

lemma seen_exists (b : p.Clear g s) (h : p.Focus g s) :
    ∃ f, p.Seen g s f := by
  obtain ⟨m,n⟩ := (h s le_rfl).2 (g.left.map (p.u.app s))
  obtain ⟨f,e⟩ := (b _).2 (g.right.map (p.stamp s) ≫ g.apply m ≫
    g.right.map (p.ticketAt s).hom)
  exact ⟨f,m,n,e⟩

variable {p g s} {f : K.obj s ⟶ A.obj s}

lemma Seen.zoom (hf : p.Seen g s f) {a : Glass F} (z : g.Zoom a) :
    p.Seen a s f := by
  obtain ⟨m,n,e⟩ := hf
  exact ⟨send z.hl m,
    by simpa only [send_comp,send_map] using congrArg (send z.hl) n,
    by simpa only [send_comp,send_map,z.move] using congrArg (send z.hr) e⟩

lemma Seen.factor (hf : p.Seen g s f) (b : p.Clear g s) :
    f ≫ i.app s = k.app s := by
  obtain ⟨m,n,e⟩ := hf
  apply (b _).1
  dsimp only
  rw [R.map_comp,g.right.map_comp,← Category.assoc,e]
  rw [Category.assoc, Category.assoc, ← map_comp, ← legAt, map_comp,
    ← Category.assoc (g.apply m), ← g.apply_map, ← g.apply_comp,n,
    g.apply_map, ← map_comp, ← map_comp, commAt, map_comp]

lemma Seen.step (hf : p.Seen g s f) {t} {f' : K.obj t ⟶ A.obj t}
    (ht : p.Seen g t f') (b : p.Clear g s) (h : p.Focus g s) (a : s ⟶ t) :
    K.map a ≫ f' = f ≫ A.map a := by
  obtain ⟨m,n,e⟩ := hf
  obtain ⟨m',n',e'⟩ := ht
  have eq : g.left.map (p.H.map a) ≫ m' = m ≫ g.left.map (p.B.map a) := by
    apply (h t (leOfHom a)).1
    dsimp only
    rw [Category.assoc,n',← map_comp,p.u.naturality,Category.assoc,
      ← map_comp,p.v.naturality,map_comp,map_comp,← Category.assoc,n]
  apply (b _).1
  dsimp only
  rw [R.map_comp,g.right.map_comp,R.map_comp,g.right.map_comp,
    ← Category.assoc, ← g.right.map_comp, ← bet_nat, g.right.map_comp,
    Category.assoc,e', ← Category.assoc, ← g.right.map_comp,stamp_nat, g.right.map_comp,
    Category.assoc, ← Category.assoc _ (g.apply m'), ← g.apply_map, ← g.apply_comp,eq,
    g.apply_comp,g.apply_map,Category.assoc (g.apply m), ← map_comp,ticket_nat,map_comp,
    ← Category.assoc (g.apply m), ← Category.assoc, ← e, Category.assoc]

variable (p)

/-- Compatible lifts from increasing prefixes. -/
lemma compare (region : ℕ → Glass F) (next : ∀ n, (region (n+1)).Zoom (region n))
    (clear : ∀ n, p.Clear (region n) n) (focus : ∀ n, p.Focus (region n) n) :
    ∃ f : K ⟶ A, f ≫ i = k ∧ ∀ n, p.Seen (region n) n (f.app n) := by
  choose f hf using fun n => p.seen_exists _ _ (clear n) (focus n)
  refine ⟨NatTrans.ofSequence f (fun n =>
    (hf n).step ((hf _).zoom (next n)) (clear n) (focus n) _),
    ?_,hf⟩
  ext n
  exact (hf n).factor (clear n)

end Film

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
