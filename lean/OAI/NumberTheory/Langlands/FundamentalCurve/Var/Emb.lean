module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Machine.Split
import OAI.NumberTheory.Langlands.Ctx.SplitMore

/-!
Generating machine embeddings. Filling a panel.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
variable {N : Ac.{0}} {P : Palette N} {A X Y : Shape}
variable {m n d : Machine P}

theorem shapeSplit (f : X.pos ↪ Y.pos) :
    ∃ Z : Shape, ∃ σ : (X.pair Z).pos ≃ Y.pos, (fstA X Z).trans σ.toEmbedding = f := by
  let S : Ctx Unit := ⟨X, fun _ => ()⟩
  let T : Ctx Unit := ⟨Y, fun _ => ()⟩
  let e : S.Emb T := ⟨f, f.injective, fun _ => rfl⟩
  obtain ⟨U, s, h⟩ := e.split
  exact ⟨U.shape, s.equiv, Function.Embedding.ext h⟩

namespace Machine.Emb

abbrev grow (m : Machine P) (f : m.A.pos ↪ A.pos) :
    m.Emb (m.grow f) := ⟨f, .refl _⟩

theorem grow_eq (m : Machine P) (f : m.A.pos ↪ A.pos) :
    ∃ (X : Shape) (u : (m.pair (Panel P X)).Iso (m.grow f)),
      grow m f = (left ..).trans u.emb := by
  obtain ⟨X, σ, rfl⟩ := shapeSplit f
  refine ⟨X, ⟨σ, (Ctx.Iso.relabelPair ..).symm.trans (Ctx.Iso.trans
    ((Ctx.Iso.refl _).pair (Z := Ctx.one) ⟨.refl _, fun k => Empty.elim k⟩) (Ctx.Iso.runit _))⟩,
    ext (fun _ => rfl) (fun _ => rfl)⟩

@[elab_as_elim]
theorem induction {p : {m n : Machine P} → m.Emb n → Prop} (i : m.Emb n)
    (iso : ∀ {m n : Machine P} (u : m.Iso n), p u.emb)
    (panel : ∀ m A, p (left m (Panel P A)))
    (leaf : ∀ m x, p (take m (.leaf x)))
    (transitive : ∀ {m n d : Machine P} (i : m.Emb n) (j : n.Emb d), p i → p j → p (i.trans j)) :
    p i := by
  have tk {A : Shape} (c b : Loom P A) : p (take ⟨A, b⟩ c) := by
    induction c using Ctx.induction generalizing b with
    | one => exact iso (.pins (Ctx.Iso.runit b).symm)
    | leaf => exact leaf _ _
    | pair c c' hc hc' =>
      exact transitive _ _
        (transitive _ _ (hc b) (hc' _))
        (iso (.pins (Ctx.Iso.assoc ..)))
  obtain ⟨b, s, h⟩ := i.p.split
  have gr : p (grow m i.a) := by
    obtain ⟨X, u, eq⟩ := grow_eq m i.a
    rw [eq]
    exact transitive _ _ (panel ..) (iso u)
  have eq : ((grow m i.a).trans (take (m.grow i.a) b)).trans (Iso.pins s).emb = i :=
    ext (fun _ => rfl) h
  rw [← eq]
  exact transitive _ _ (transitive _ _ gr (tk ..)) (iso _)

/-- Any anchor embedding out of a panel. -/
abbrev ofPanel (n : Machine P) (f : A.pos ↪ n.A.pos) : (Panel P A).Emb n :=
  ⟨f, Empty.elim, fun {i} => Empty.elim i, fun i => Empty.elim i⟩

theorem panel_ext {i j : (Panel P A).Emb n} (h : i.a = j.a) : i = j :=
  ext (by rw [h]; exact fun _ => rfl) (fun k => Empty.elim k)

/-- Filling a panel. -/
abbrev fill (m : Machine P) (i : (Panel P m.A).Emb n) :
    m.Emb (n.take (shiftL i.a m.pins)) :=
  (flash m).trans (i.add m.pins)

abbrev flashIso (m : Machine P) :
    m.Iso ((Panel P m.A).take m.pins) :=
  .pins (Ctx.Iso.lunit _).symm

theorem fill_split (i : m.Emb n) :
    ∃ (b : Loom P n.A) (j : (Panel P m.A).Emb ⟨n.A, b⟩)
      (s : (b.pair (shiftL j.a m.pins)).Iso n.pins),
      (fill m j).trans (Iso.pins s).emb = i := by
  obtain ⟨b, j, s, eq⟩ :=
    split (m := Panel P m.A) m.pins ((flashIso m).symm.emb.trans i)
  exact ⟨b, j, s, congrArg ((flash m).trans ·) eq⟩

theorem fill_trans (m : Machine P) (i : (Panel P m.A).Emb n) (e : n.Emb d) :
    (fill m i).trans (e.add (shiftL i.a m.pins)) = fill m (i.trans e) :=
  ext (fun _ => rfl) (fun _ => rfl)

end Machine.Emb
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
