module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stack.Align
public import OAI.NumberTheory.Langlands.BUP.Assemble

/-! # Splitting on clean representatives -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stack

open DG CategoryTheory Filter Limits

variable {ι : Type} {L : Lab ι}
  {I : Type} {U : UFrame I}
  {J : I → Type} {V : ∀ i, UFrame (J i)}
  {K : Type} {W : UFrame K}
  {s : Stack U V W L} {d : ℕ}

private theorem map_heq {A B : DGCat.{0}} {F G : A.Obj ⥤ B.Obj}
    (e : F = G) {x y} (u : x ⟶ y) : F.map u ≍ G.map u := e ▸ .refl _

private theorem assemble_map {C : I → DGCat.{0}} (B : BUP U C)
    {A : DGCat.{0}} (f : ∀ i, Enh A (C i)) (h : ∀ x, B.Bulk fun i => (f i).ob x)
    {x y : A.Obj} (u : x ⟶ y) (i) :
    B.speck ((B.assemble f h).h.map u) i = (f i).h.map u := by
  have e : (B.assemble f h).h ⋙ (B.eval i).h = (f i).h := by
    rw [← Strict.enh_h, ← DGCat.Obj.comp_h, Strict.enh_comp]
    exact congrArg _ (B.assemble_proj f h i)
  exact eq_of_heq (map_heq e u)

abbrev incl (s : Stack U V W L) : Strict s.clean s.F.pre := s.F.pre.ι _

section Row

variable {i : I} (r : (s.row i).Stock d)

def cut : Enh s.clean (s.R i).pre :=
  (s.R i).assemble (fun j => (s.F.eval (s.r ⟨i,j⟩)).enh.comp s.incl.enh)
    (fun x => Clean.share x.2 r)

theorem cut_map {x y : s.clean.Obj} (u : x ⟶ y) :
    (cut r).h.map u = s.pieceMap (s.incl.h.map u) (Clean.share x.2 r) (Clean.share y.2 r) := by
  apply (s.R i).speck_ext
  intro j
  unfold cut
  erw [ assemble_map, DGCat.Obj.comp_h_map, Strict.enh_h_map,
    Strict.enh_h_map, pieceMap_speck]
  rfl

end Row

structure Tier (s : Stack U V W L) where
  send : Enh s.clean s.N.pre
  plug (x : s.clean.Obj) {i} (h : s.Share x.1 i) :
    (s.R i).ob (s.piece h) ⟶ (send.ob x).1 i
  iso (x) : ∀ᶠ i in U.f, ∀ h : s.Share x.1 i, IsIso (plug x h)
  natural {x y : s.clean.Obj} (u : x ⟶ y) :
    ∀ᶠ i in U.f, ∀ (hx : s.Share x.1 i) (hy : s.Share y.1 i),
      (s.R i).q.h.map (s.pieceMap (s.incl.h.map u) hx hy) ≫ plug y hy =
        plug x hx ≫ s.N.speck (send.h.map u) i

def Tier.link (t : s.Tier) (x : s.clean.Obj) : s.Link :=
  ⟨x.1,t.send.ob x,t.plug x,t.iso x⟩

theorem Tier.aligned (t : s.Tier) {x y : s.clean.Obj} (u : x ⟶ y) :
    (t.link x).Aligned (t.link y) (s.incl.h.map u) (t.send.h.map u) := t.natural u

private theorem triv_square {A : Type} [Category* A] {x y : A}
    (u v : x ⟶ y) (e : u = v) : v ≫ 𝟙 _ = 𝟙 _ ≫ u := by
  rw [e,Category.comp_id,Category.id_comp]

private theorem produce (s : Stack U V W L) (d : ℕ) (i : I) :
    ∃ (f : Enh s.clean (s.R i).cat)
      (p : ∀ x : s.clean.Obj, ∀ h : s.Share x.1 i, (s.R i).ob (s.piece h) ⟶ f.ob x),
      (s.row i).Stock d →
        (∀ x h, IsIso (p x h)) ∧
        ∀ (x y) (u : x ⟶ y) hx hy,
          (s.R i).q.h.map (s.pieceMap (s.incl.h.map u) hx hy) ≫ p y hy =
            p x hx ≫ f.h.map u := by
  by_cases r : (s.row i).Stock d
  · refine ⟨(s.R i).q.comp (cut r), fun x _ => 𝟙 _, fun _ => ⟨fun _ h => ?_, fun x y u _ _ => ?_⟩⟩
    · exact inferInstanceAs (IsIso (𝟙 ((s.R i).ob (s.piece h))))
    · exact triv_square (((s.R i).q.comp (cut r)).h.map u) _
        (((s.R i).q.comp_h_map (cut r) u).trans
          (congrArg (s.R i).q.h.map (cut_map r u)))
  · obtain ⟨f,_⟩ := Stable.zero (C := s.clean.bar ⤇ (s.R i).cat)
    exact ⟨f, fun _ _ => 0, fun w => (r w).elim⟩

theorem Good.tier [BookLaw] (g : s.Good d) : Nonempty s.Tier := by
  choose f p w using produce s d
  have b (x : s.clean.Obj) : s.N.Bulk fun i => (f i).ob x := by
    apply g.stack (x := x.1)
    filter_upwards [g.rows] with i r h
    have := (w i r).1 x h
    exact ⟨asIso (p i x h)⟩
  refine ⟨⟨s.N.assemble f b, fun x {i} => p i x, ?_, ?_⟩⟩
  · exact fun x => g.rows.mono fun i r => (w i r).1 x
  · intro x y u
    filter_upwards [g.rows] with i r hx hy
    erw [assemble_map]
    exact (w i r).2 x y u hx hy

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stack
