module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Fire
public import OAI.NumberTheory.Langlands.CouplingAttainment
import OAI.NumberTheory.Langlands.Ac.Quiver.Countable
import OAI.NumberTheory.Langlands.BiATBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Law.Calc
import OAI.NumberTheory.Langlands.ActionA.InternalBasic

/-!
# Docking by realization, and wiring by approximate uniqueness

Fix a finite shape of wires in the literal wire category A. One wire
also supports a cut in the realization category C. Realize the law of
the extended shape outright in A, and couple these realizations
identifying the extended diagram. On the original shape we now have
two diagrams in A, the new realization and the literal wires, with
the same law since in the common ambient they are identified.
After amplification we can exchange the realization for the literal
wires by an isomorphism (approximately commuting with the arrows).
Transport the cut exactly and incur only small glitches.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open Law ActionA

variable {A C : Ac.{0}} [Tensor A] [Abel A] [Measured A] [Abel C] [Measured C]
  {T : ActionA C A}

namespace Splice

open CategoryTheory.Langlands

private theorem own_eq {S : Ac.{0}} (i j : ModFun (regular A) T)
    (hi : i.toAF.Scales 1) (hj : j.toAF.Scales 1)
    {X Y : AF S A} (e : AI (X.seq i.toAF) (Y.seq j.toAF)) : own X = own Y := calc
  _ = (T.law.pull i).pull X := by rw [ModFun.scales_pull hi]; rfl
  _ = (T.law.pull j).pull Y := observeBi_iso (T.preAI e (.refl (AF.id A)))
  _ = _ := by rw [ModFun.scales_pull hj]; rfl

private theorem dock (co : T.Coherent) (re : T.IsRealizable)
    (a : Attains A) (c : Couples A)
    {S : Ac.{0}} [Countable S] [∀ X Y : S, Countable (Mor X Y)] (F : AF S C) :
    ∃ (d : Dock T) (G : AF S A),
      Nonempty (AI (F.seq d.z.toAF) (G.seq d.raw.toAF)) := by
  obtain ⟨G, eq⟩ := a.realize (Realizable.pull re F)
  have r : (regular A).IsRealizable := realizable_own (AF.id A)
  have e : T.law.pull F = (regular A).law.pull G := eq.symm
  obtain ⟨E, _, _, U, z, j, _, _, m, h, k, w⟩ := c co (regular_coherent _) re r e
  exact ⟨⟨E, U, m, z, j, h, k⟩, G, w⟩

private theorem transfer {S : Ac.{0}} (F : AF S C) (d : Dock T) (G : AF S A)
    (e : AI (F.seq d.z.toAF) (G.seq d.raw.toAF)) {u v} (t : Mor u v) :
    (e.app v).hom.push (d.z.sub (F.map t).range) = d.raw.sub (G.map t).range := by
  rw [d.hz.exact.sub_range, d.hr.exact.sub_range, ← Mor.range_seq]
  erw [e.natural, (e.app u).hom_epic.range_seq]
  rfl

variable (Q : Ac.Quiver.{0}) (v : Q.Vertex)

@[instance_reducible] private def extend : Ac.Quiver where
  Vertex := Option Q.Vertex
  Edge := Option Q.Edge
  src := Option.map Q.src
  tgt := fun a => some (a.elim v Q.tgt)

@[instance_reducible] private def marked (X : Q.cat C) (K : Sb (Q.eval v X)) :
    AF (extend Q v).free C :=
  (extend Q v).walk ((extend Q v).obj
    (fun w => Option.elim w K.obj (Q.eval · X))
    (by
      intro a
      cases a with
      | none => exact K.incl
      | some a => exact Q.arrow a X))

variable (i : ModFun (regular A) T) (X : Q.cat A)

private theorem marked_dock [Countable Q.Vertex] [Countable Q.Edge]
    (co : T.Coherent) (re : T.IsRealizable) (a : Attains A) (c : Couples A)
    (K : Sb (i (Q.eval v X))) :
    ∃ (d : Dock T) (Y : Q.cat A) (L : Sb (Q.eval v Y))
      (g : ∀ w, IsoA ((i.seq d.z) (Q.eval w X)) (d.raw (Q.eval w Y))),
      (g v).hom.push (d.z.sub K) = d.raw.sub L ∧
      ∀ t, (i.seq d.z).map (Q.arrow t X) ≫ₐ (g _).hom =
        (g _).hom ≫ₐ d.raw.map (Q.arrow t Y) := by
  let P := extend Q v
  let F := marked Q v (Q.map i.toAF X) K
  have : Countable P.Vertex := inferInstanceAs (Countable (Option _))
  have : Countable P.Edge := inferInstanceAs (Countable (Option _))
  obtain ⟨d, G, ⟨e⟩⟩ := dock co re a c F
  let Y := Q.obj (fun w => G (P.dot (some w))) (fun t => G.map (P.jump (some t)))
  refine ⟨d, Y, (G.map (P.jump none)).range, (fun w => e.app (P.dot (some w))),
    ?_, fun t => e.natural (P.jump (some t))⟩
  have h := transfer F d G e (P.jump none)
  have eq : (F.map (P.jump none)).range = K := K.range_incl
  rw [eq] at h
  exact h

private theorem approx [Countable Q.Vertex] [Finite Q.Edge] (a : Attains A)
    (hi : i.toAF.Scales 1) (j : ModFun (regular A) T) (hj : j.toAF.Scales 1)
    (Y : Q.cat A)
    (g : ∀ w, IsoA (i (Q.eval w X)) (j (Q.eval w Y)))
    (nat : ∀ t, i.map (Q.arrow t X) ≫ₐ (g _).hom = (g _).hom ≫ₐ j.map (Q.arrow t Y))
    {δ : ℝ} (pos : 0 < δ) :
    ∃ (B : A) (e : ∀ w, IsoA (Q.eval w Y ⊗ₒ B) (Q.eval w X ⊗ₒ B)),
      len A B = 1 ∧ ∀ t, (len A).rk (Q.arrow t Y ▷ₐ B ≫ₐ (e _).hom -
        (e _).hom ≫ₐ Q.arrow t X ▷ₐ B) ≤ δ := by
  let f : AI ((Q.walk X).seq i.toAF) ((Q.walk Y).seq j.toAF) :=
    Q.lineIso (Q.iso g fun t => (nat t).symm)
  classical
  let := Fintype.ofFinite Q.Edge
  let t : Q.Edge → WireArrow Q.free := fun z => ⟨_, _, Q.jump z⟩
  obtain ⟨B, e, b, h⟩ := a.approx_iso (own_eq i j hi hj f).symm (Finset.univ.image t) δ pos
  exact ⟨B, (e <| Q.dot ·), b, fun z => h (Q.jump z)
    (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩)⟩

section
variable (j : ModFun (regular A) T) {x y x' y' B : A}
  (g : IsoA (i x) (j y))
  (e : IsoA (y ⊗ₒ B) (x ⊗ₒ B))

-- First amplify g on the right.
private def stretch (B : A) : IsoA (i (x ⊗ₒ B)) (j (y ⊗ₒ B)) :=
  (i.move x B).symm.trans (((T.right B).iso g).trans (j.move y B))

omit [Abel A] [Measured A] [Abel C] [Measured C] in
private lemma stretch_eq (B : A) :
    (i.move x B).hom ≫ₐ (stretch i j g B).hom =
      (T.right B).map g.hom ≫ₐ (j.move y B).hom :=
  (i.move x B).hom_inv_seq _

omit [Abel A] [Measured A] [Abel C] [Measured C] in
private lemma stretch_nat (g' : IsoA (i x') (j y'))
    {a : Mor x x'} {b : Mor y y'}
    (nat : i.map a ≫ₐ g'.hom = g.hom ≫ₐ j.map b) (B : A) :
    i.map (a ▷ₐ B) ≫ₐ (stretch i j g' B).hom =
      (stretch i j g B).hom ≫ₐ j.map (b ▷ₐ B) := by
  apply (i.move x B).hom_isIso.cancel_left.mp
  have h : (T.right B).map (i.map a) ≫ₐ (i.move x' B).hom =
      (i.move x B).hom ≫ₐ i.map (a ▷ₐ B) := i.natural ..
  rw [← Mor.seq_assoc, ← h, Mor.seq_assoc, stretch_eq,
    ← Mor.seq_assoc, ← AF.map_seq, nat, AF.map_seq, Mor.seq_assoc,
    ← Mor.seq_assoc (i.move x B).hom, stretch_eq, Mor.seq_assoc]
  exact congrArg (_ ≫ₐ ·) (j.natural b (aid B))

omit [Measured C] [Measured A] [Abel A] in
private lemma stretch_sub (V : Sb (i x)) (ex : (T.right B).Exact) :
    (stretch i j g B).hom.push (i.cyl B V) = j.cyl B (g.hom.push V) := by
  unfold ModFun.cyl
  rw [← Mor.seq_push, stretch_eq, Mor.seq_push, ex.sub_push]

-- Join g with an approximate identification.
private def trail : Plug i j (x ⊗ₒ B) :=
  (stretch i j g B).trans (j.iso e)

private lemma trail_defect (g' : IsoA (i x') (j y'))
    (e' : IsoA (y' ⊗ₒ B) (x' ⊗ₒ B)) {a : Mor x x'} {b : Mor y y'}
    (nat : i.map a ≫ₐ g'.hom = g.hom ≫ₐ j.map b) (hj : j.toAF.Scales 1) :
    (trail i j g e).defect (trail i j g' e') (a ▷ₐ B) =
      (len A).rk (b ▷ₐ B ≫ₐ e'.hom - e.hom ≫ₐ a ▷ₐ B) := by
  change (len C).rk (_ ≫ₐ (stretch i j g' B).hom ≫ₐ j.map e'.hom -
    ((stretch i j g B).hom ≫ₐ j.map e.hom) ≫ₐ j.map (a ▷ₐ B)) = _
  rw [← Mor.seq_assoc, stretch_nat i j g g' nat, Mor.seq_assoc, Mor.seq_assoc,
    ← Mor.seq_sub, ← j.map_seq, ← j.map_seq, ← AF.map_sub,
    (len C).rk_epic_seq (stretch i j g B).hom_epic, hj.rk_eq]

-- Switch right and left.
omit [Abel A] [Measured A] in
private lemma defect_via {x x' z z' : A} (p : Plug i j x) (q : Plug i j x')
    (s : IsoA x z) (t : IsoA x' z') {a : Mor x x'} {b : Mor z z'}
    (sq : a ≫ₐ t.hom = s.hom ≫ₐ b) :
    (p.via s).defect (q.via t) b = p.defect q a := by
  unfold Plug.defect
  have h : (i.map s.hom).Epic := (i.iso s).hom_epic
  have k : (j.map t.hom).Monic := (j.iso t).hom_monic
  rw [← (len C).rk_epic_seq h, Mor.seq_sub, ← Mor.seq_assoc, ← i.map_seq,
    ← sq, i.map_seq, Mor.seq_assoc, Plug.via_eq, ← Mor.seq_assoc (i.map s.hom),
    Plug.via_eq, Mor.seq_assoc, ← j.map_seq, ← sq, j.map_seq]
  rw [← Mor.seq_assoc, ← Mor.seq_assoc p.hom, ← Mor.sub_seq,
    (len C).rk_seq_monic _ k]

private def cross : Plug i j (B ⊗ₒ x) :=
  (trail i j g e).via (tBraid x B)

omit [Measured C] [Measured A] in
private lemma crossed [TensorExact A] (V : Sb (i x)) {L : Sb y}
    (mat : g.hom.push V = j.sub L) (ex : (T.right B).Exact) (hj : j.toAF.Exact) :
    ∃ W, (cross i j g e).hom.push (i.front B V) = j.sub W := by
  let b := (tBraid x B).hom
  refine ⟨b.push (e.hom.push ((tRight B).sub L)), ?_⟩
  rw [hj.sub_push, hj.sub_push, j.cyl_sub _ _ (tRight_exact _) hj, ← mat,
    ← stretch_sub i j g V ex, ModFun.front, cross, ← Mor.seq_push, Plug.via_eq, Mor.seq_push]
  erw [← Mor.seq_push (stretch i j g B).hom]
  rfl

end

variable [TensorExact A]

private theorem rig [Countable Q.Vertex] [Finite Q.Edge]
    (co : T.Coherent) (re : T.IsRealizable) (m : T.IsMeasured)
    (a : Attains A) (c : Couples A) (hi : i.toAF.Scales 1)
    (K : Sb (i (Q.eval v X))) {δ : ℝ} (pos : 0 < δ) :
    ∃ (d : Dock T) (B : A) (p : ∀ w, d.Socket i (B ⊗ₒ Q.eval w X)),
      len A B = 1 ∧ d.Offers (p v) K ∧
      ∀ t, (p (Q.src t)).defect (p (Q.tgt t)) (B ◁ₐ Q.arrow t X) ≤ δ := by
  obtain ⟨d, Y, L, g, mat, nat⟩ := marked_dock Q v i X co re a c K
  obtain ⟨B, e, b, good⟩ := approx Q (i.seq d.z) X a (hi.seq_one d.hz) d.raw d.hr Y g nat pos
  refine ⟨d, B, (fun w => cross _ _ (g w) (e w)), b, ?_, ?_⟩
  · unfold Dock.Offers
    rw [← i.seq_front d.hz.exact B (m.right_exact B)]
    exact crossed _ _ _ _ _ mat (d.m.right_exact B) d.hr.exact
  · intro t
    unfold cross
    rw [defect_via _ _ _ _ _ _ (tBraid_nat (Q.arrow t X) (aid B)),
      trail_defect _ _ _ _ _ _ (nat t) d.hr]
    exact good t

public theorem exists_splice (co : T.Coherent) (re : T.IsRealizable) (m : T.IsMeasured)
    (a : Attains A) (c : Couples A) (hi : i.toAF.Scales 1) : Splice hi := by
  classical
  intro x K l δ pos
  let E := l.toFinset
  let V := insert (tUnit A) (insert x (E.image (·.1) ∪ E.image (·.2.1)))
  have hs (t) (h : t ∈ E) : t.1 ∈ V :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)))
  have ht (t) (h : t ∈ E) : t.2.1 ∈ V :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)))
  have hx : x ∈ V := by simp [V]
  let R : Ac.Quiver := ⟨V, E, (fun t => ⟨_, hs _ t.property⟩), fun t => ⟨_, ht _ t.property⟩⟩
  have : Countable R.Vertex := inferInstanceAs (Countable V)
  have : Finite R.Edge := inferInstanceAs (Finite E)
  let X : R.cat A := R.obj (fun w => Subtype.val w) fun t => (Subtype.val t).2.2
  obtain ⟨d, B, p, b, mat, good⟩ := rig R ⟨x, hx⟩ i X co re m a c hi K pos
  let old : (w : V) → d.Socket i (B ⊗ₒ w) := p
  let pad : d.Socket i B := (old ⟨tUnit A, Finset.mem_insert_self ..⟩).via (tRUnit B)
  let q (y : A) : d.Socket i (B ⊗ₒ y) :=
    if h : y ∈ V then old ⟨y, h⟩ else pad.extend y
  have eq (y : A) (h : y ∈ V) : q y = old ⟨y, h⟩ := dite_eq_left h
  refine ⟨d, B, q, b, ?_, fun t h => ?_⟩
  · rw [eq x hx]
    exact mat
  · have mem : t ∈ E := List.mem_toFinset.mpr h
    change (q t.1).defect (q t.2.1) (B ◁ₐ t.2.2) ≤ δ
    rw [eq _ (hs _ mem), eq _ (ht _ mem)]
    exact good ⟨t, mem⟩

end Splice

public theorem hasSplicing [TensorMeasured A] [EnvelopeAPI] (a : Attains A)
    (c : Couples A) : HasSplicing A := by
  intro C _ _ T co re i hi
  exact Splice.exists_splice i co re re.measured a c hi

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
