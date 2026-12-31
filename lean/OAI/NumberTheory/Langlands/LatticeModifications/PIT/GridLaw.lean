module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.License
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Rich
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Packet
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.Test
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Projective pencils from grids — theorem interface

Construction theorem and renewal for the packet tester. For the
construction see `Frame`. This file packages the resulting pencil
(assuming validity). Proofs of validity follow separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Probe _root_.CategoryTheory Supply

variable {I σ D ι : Type} [Finite σ] [AddCommGroup D]
variable {M : Machine I} {d : σ → ℕ}

namespace Atlas

variable (A : Atlas M d) (e : Edict M D ι) (o : Entry I D)
  (θ : σ → ℚ →+ Entry I D)

/-- The raw construction satisfies the packet requirements for a representation. -/
structure Live : Prop where
  ok (x) : e.program.ok (A.sheet o θ x)
  footprint (x) : ∀ᶠ i in e.st.U.f, (A.box x).use i ⊆ A.whole i
  go {x y} (f : bundle d x ⟶ bundle d y) :
    e.program.Go false (A.sheet o θ x) (A.sheet o θ y) (A.arrow f)
  id (x) : (A.arrow (𝟙 (bundle d x))).Same e.st.U (.id _ _)
  seq {x y z} (f : bundle d x ⟶ bundle d y) (g : bundle d y ⟶ bundle d z) :
    (A.arrow (f ≫ g)).Same e.st.U ((A.arrow f).seq (A.arrow g))

variable {A e o θ}

namespace Live

variable (h : A.Live e o θ)

@[instance_reducible]
def packet (x : σ → ℚ) : e.Packet := ⟨A.sheet o θ x, h.ok x⟩

def send {x y} : (bundle d x ⟶ bundle d y) →ₗ[ℚ] (h.packet x ⟶ h.packet y) :=
  (e.program.arrow _ _).comp A.arrow

@[instance_reducible]
def line : Line ℚ d ⥤ e.Packet where
  obj X := h.packet (Line.level X)
  map {X Y} f := h.send (x := Line.level X) (y := Line.level Y) f
  map_id X := e.program.arrow_congr _ _ (h.id (Line.level X))
  map_comp {X Y Z} f g :=
    let x := Line.level X
    let y := Line.level Y
    let z := Line.level Z
    (e.program.arrow_congr _ _ (h.seq (x := x) (y := y) (z := z) f g)).trans
      (e.program.arrow_comp (h.go f) (h.go g)).symm

instance lineAdd : h.line.Additive :=
  ⟨fun {X Y} f g => map_add (h.send (x := Line.level X) (y := Line.level Y)) f g⟩

theorem compatible {p : e.Packet}
    (fr : ∀ᶠ i in e.st.U.f, Disjoint (p.val.box.use i) (A.whole i)) (X) :
    Program.Compatible p (h.line.obj X) := by
  rw [e.compatible]
  filter_upwards [fr, h.footprint (Line.level X)] with i f v using f.mono_right v

/-- With zero origin, fees have eventually exact width. -/
theorem exact_year (h : A.Live e 0 θ) (x) :
    ∀ᶠ i in e.st.U.f, (tag 0 θ x).year i = (tag 0 θ x).width := by
  have pos (y) : ∀ᶠ i in e.st.U.f, (tag 0 θ y).width ≤ (tag 0 θ y).year i :=
    (e.packet_parcel (h.packet y)).approaches.le
  have neg : tag 0 θ (-x) = -(tag 0 θ x) := by simp [tag]
  have h' := pos (-x)
  rw [neg] at h'
  filter_upwards [pos x, h'] with i p q
  exact le_antisymm (neg_le_neg_iff.mp q) p

end Live

variable (A e o θ)

/-- The constructed representation actually yields a pencil for the specified stencil. -/
structure Ready (s : Lab.Stencil σ ι) : Prop extends A.Live e o θ where
  rank (x) : PIT.rank M e.st.U (A.box x) = 1
  label (x) : e.head.lab (A.sheet o θ x).tag = s.label x
  koszul (x a) {t : ℚ} (ht : 0 ≤ t) :
    e.program.test.null (Cube.tot (Probe.koszul d x a ht ⋙ toLive.line))
  koszul_wl {p : e.Packet}
    (fr : ∀ᶠ i in e.st.U.f, Disjoint (p.val.box.use i) (A.whole i))
    (x a) {t : ℚ} (ht : 0 ≤ t) :
    e.program.test.null (Cube.tot (Probe.koszul d x a ht ⋙
      Program.acted toLive.line (toLive.compatible (p := p) fr)))

variable {A e o θ}

namespace Ready

variable {s : Lab.Stencil σ ι} (h : A.Ready e o θ s)

@[instance_reducible]
def pencil : e.program.test.Pencil d s where
  f := h.line
  add := h.toLive.lineAdd
  rank := h.rank
  label := h.label
  koszul := h.koszul

/-- Object equation (definitional). -/
theorem pencil_obj (x) :
    (h.pencil.f.obj (bundle d x) : e.Packet).val = A.sheet o θ x :=
  rfl

/-- Arrow equation (definitional). See also `Live.go` for admissibility of the representative. -/
theorem pencil_map {x y} (f : bundle d x ⟶ bundle d y) :
    h.pencil.f.map f = e.program.arrow (h.packet x) (h.packet y) (A.arrow f) :=
  rfl

end Ready

end Atlas

/-- Existence of licensed atlases in bounded dimensions at every interior stencil. -/
def Edict.Gridded (e : Edict M D ι) (n : ℕ) : Prop :=
  ∀ ⦃σ : Type⦄ [Finite σ] (s : Lab.Stencil σ ι),
    (∀ a, e.head.cone.Pos (Lab.qr (s.dir a))) →
      ∃ (d : σ → ℕ) (A : Atlas M d) (o : Entry I D) (θ : σ → ℚ →+ Entry I D)
          (r : σ → Region M),
        (∀ a, d a ≤ n) ∧ A.Licit e o θ r ∧ s = e.stencil o θ

/-- Construction theorem specification. -/
class GridLaw : Prop where
  ready {I σ D ι : Type} [Finite σ] [AddCommGroup D]
    {M : Machine I} {e : Edict M D ι} {d : σ → ℕ} {A : Atlas M d}
    {o θ r} : A.Licit e o θ r → e.Basic → A.Ready e o θ (e.stencil o θ)
  uses {I σ D ι : Type} [Finite σ] [AddCommGroup D]
    {M : Machine I} {e : Edict M D ι} {d : σ → ℕ} {A : Atlas M d}
    {o θ r} : A.Licit e o θ r → e.Basic →
    ∀ {s : Region M}, (∀ a, ∀ᶠ i in e.st.U.f, r a i ≤ s i) →
    ∀ {x y} (f : bundle d x ⟶ bundle d y), (A.arrow f).Uses e.st.U s

variable [GridLaw] {e : Edict M D ι}

namespace Atlas.Licit

variable {A : Atlas M d} {o θ r} (h : A.Licit e o θ r)
include h

theorem ready (b : e.Basic) : A.Ready e o θ (e.stencil o θ) :=
  GridLaw.ready h b

theorem ready' (b : e.Basic) {s} (hs : s = e.stencil o θ) : A.Ready e o θ s :=
  hs ▸ h.ready b

theorem uses (b : e.Basic) {s : Region M} (hr : ∀ a, ∀ᶠ i in e.st.U.f, r a i ≤ s i)
    {x y} (f : bundle d x ⟶ bundle d y) : (A.arrow f).Uses e.st.U s :=
  GridLaw.uses h b hr f

omit [GridLaw] in
theorem usage : Usage e.st.U e.st.K e.st.F e.roles A.whole := by
  have ax (a : σ) : Usage e.st.U e.st.K e.st.F e.roles (A.axis a).whole :=
    (h.axis a).usage.union (h.axis a).anchor
  have axes (s : Finset σ) : Usage e.st.U e.st.K e.st.F e.roles
      (fun i => s.biUnion (fun a => (A.axis a).whole i)) := by
    classical
    induction s using Finset.induction with
    | empty => simp only [Finset.biUnion_empty]; exact Usage.empty
    | insert a _ _ ih =>
      simp only [Finset.biUnion_insert]
      exact (ax a).union ih
  let := Fintype.ofFinite σ
  exact h.origin.usage.union (axes .univ)

end Atlas.Licit

namespace Edict

variable {n : ℕ}

theorem Gridded.rich (h : e.Gridded n) (b : e.Basic) (g : e.program.test.Good) :
    e.program.test.Rich n where
  toGood := g
  finite := b.heading.finite
  pencil s hs := by
    obtain ⟨d, A, o, θ, r, hd, hA, he⟩ := h s hs
    exact ⟨d, hd, ⟨(hA.ready' b he).pencil⟩⟩

section

omit [GridLaw]

private structure Lane (e : Edict M D ι) (n : ℕ) where
  d : ℕ
  bound : d ≤ n
  fee : ℚ →+ Entry I D
  pays : e.GridFee fee
  grid : Grid M d
  r : Region M
  licit : grid.Licit e.loom fee r

private def Lane.sep (x y : Lane e n) : Prop :=
  ∀ᶠ i in e.st.U.f, Disjoint (x.grid.whole i) (y.grid.whole i) ∧ Disjoint (x.r i) (y.r i)

private theorem lanes (h : e.GridRenew n)
    {k} (z : Fin k → ι → ℚ) (pos : ∀ a, e.head.cone.Pos (Lab.qr (z a)))
    (r : Region M) (hr : ∀ᶠ i in e.st.U.f, r i ≤ e.region i ∧ (M.bench i).S.Bank (r i))
    (W : I → Tokens) (u : Usage e.st.U e.st.K e.st.F e.roles W) :
    ∃ xs : Fin k → Lane e n, (Pairwise fun a b => (xs a).sep (xs b)) ∧
      ∀ a, e.head.lab ((xs a).fee 1) = z a ∧
        ∀ᶠ i in e.st.U.f, Disjoint (W i) ((xs a).grid.whole i) ∧ (xs a).r i ≤ r i := by
  induction k generalizing r W with
  | zero => exact ⟨Fin.elim0, fun {a} => a.elim0, fun a => a.elim0⟩
  | succ k ih =>
    choose! s t hs ht sr tr dis using
      (fun i (p : (M.bench i).S.Bank (r i)) => p.split)
    obtain ⟨d, θ, g, hd, lab, pay, lic, fresh⟩ := h (z 0) (pos 0) s
      (hr.mono fun i p => ⟨(sr i p.2).trans p.1, hs i p.2⟩) W u
    obtain ⟨xs, pair, spec⟩ := ih (z ∘ Fin.succ) (fun _ => pos _) t
      (hr.mono fun i p => ⟨(tr i p.2).trans p.1, ht i p.2⟩) (fun i => W i ∪ g.whole i)
      (u.union (lic.usage.union lic.anchor))
    let x : Lane e n := ⟨d, hd, θ, pay, g, s, lic⟩
    have apart (a) : x.sep (xs a) := by
      filter_upwards [hr, (spec a).2] with i p q
      exact ⟨(Finset.disjoint_union_left.mp q.1).2, (dis i p.2).mono_right q.2⟩
    refine ⟨Fin.cons x xs, ?_, ?_⟩
    · intro a b
      cases a using Fin.cases <;> cases b using Fin.cases <;> intro ne
      · contradiction
      · simpa using apart _
      · rename_i a
        rw [Fin.cons_zero, Fin.cons_succ]
        exact (apart a).mono fun _ p => ⟨p.1.symm, p.2.symm⟩
      · rw [Fin.cons_succ, Fin.cons_succ]
        exact pair (fun e => ne (congrArg _ e))
    · intro a; cases a using Fin.cases
      · rw [Fin.cons_zero]
        refine ⟨lab, ?_⟩
        filter_upwards [fresh, hr] with i p q using ⟨p, sr i q.2⟩
      · rename_i a
        rw [Fin.cons_succ]
        refine ⟨(spec a).1, ?_⟩
        filter_upwards [hr, (spec a).2] with i p q
        exact ⟨(Finset.disjoint_union_left.mp q.1).1, q.2.trans (tr i p.2)⟩

theorem GridRenew.gridded (h : e.GridRenew n) (b : e.Basic) (g : e.program.test.Ranked) :
    e.Gridded n := by
  intro τ _ s pos
  obtain ⟨p, ho, hp⟩ := g.realize s.origin 1 (by norm_num)
  let u : e.Packet := p
  let := Fintype.ofFinite τ
  let v := Fintype.equivFin τ
  obtain ⟨xs, pair, spec⟩ := lanes h (s.dir ∘ v.symm) (fun _ => pos _) e.region
    (b.bank.mono fun _ w => ⟨le_rfl, w⟩) _ (e.packet_parcel u).usage
  refine ⟨fun a => (xs (v a)).d, ⟨u.val.box, fun a => (xs (v a)).grid⟩, u.val.tag,
    fun a => (xs (v a)).fee, fun a => (xs (v a)).r, fun a => (xs (v a)).bound, ?_, ?_⟩
  · exact ⟨e.packet_parcel u, hp, fun a => (xs (v a)).pays, fun a => (xs (v a)).licit,
      fun a => (spec (v a)).2.mono fun _ => And.left,
      fun {_ _} ne => (pair (v.injective.ne ne)).mono fun _ => And.left,
      fun {_ _} ne => (pair (v.injective.ne ne)).mono fun _ => And.right⟩
  · refine Lab.Stencil.ext ho.symm (funext fun a => ?_)
    simpa [stencil] using (spec (v a)).1.symm

end

theorem GridRenew.rich (h : e.GridRenew n) (b : e.Basic) (g : e.program.test.Good) :
    e.program.test.Rich n :=
  (h.gridded b g.toRanked).rich b g

end Edict

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
