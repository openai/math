module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Null

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

/-!
A raw matrix that's a test unit even after any compatible single whisker.
One-cube declarations imply this for the edge; applied to convoys and pulses.
-/

open Program

lemma vbit (v : Vtx 1) : v = ⊥ ∨ v = ⊤ := by
  cases h : v 0
  · left; funext i; rw [Subsingleton.elim i 0,h]; rfl
  · right; funext i; rw [Subsingleton.elim i 0,h]; rfl

lemma vlt {v w : Vtx 1} (h : v ≤ w) : v = w ∨ v = ⊥ ∧ w = ⊤ := by
  rcases vbit v with rfl|rfl
  · rcases vbit w with rfl|rfl
    · exact .inl rfl
    · exact .inr ⟨rfl,rfl⟩
  · exact .inl (le_antisymm h le_top)

structure Boot (c : Course e) (p q : e.Packet) (f : MX M p.val.box q.val.box) : Prop where
  go : e.program.Go false p.val q.val f
  iso : IsIso (c.test.gen.map (e.program.arrow p q f))
  whisk_iso {x} (a : Compatible x p) (b : Compatible x q) :
    IsIso (c.test.gen.map (whisk a b (e.program.arrow p q f)))

variable {c : Course e} {p q r : e.Packet}

namespace Boot
variable {f : MX M p.val.box q.val.box} {g : MX M q.val.box r.val.box}

lemma of_heq (h : Boot c p q f) {p' q' f'} (a : p.val = p'.val) (b : q.val = q'.val)
    (w : HEq f f') : Boot c p' q' f' := by
  cases p; cases q; cases p'; cases q'; cases a; cases b; cases w; exact h

lemma congr (h : Boot c p q f) {f'} (w : f.Same e.st.U f') : Boot c p q f' where
  go := h.go.congr w
  iso := (e.program.arrow_congr p q w) ▸ h.iso
  whisk_iso a b := (e.program.arrow_congr p q w) ▸ h.whisk_iso a b

lemma ofIso (s : e.program.Go false p.val q.val f) (u : p ≅ q)
    (h : e.program.arrow p q f = u.hom) : Boot c p q f where
  go := s
  iso := by rw [h]; infer_instance
  whisk_iso a b := by
    rw [h]
    change IsIso (c.test.gen.map ((whiskIso a b u).hom))
    infer_instance

lemma seq (h : Boot c p q f) (k : Boot c q r g)
    (d : ∀ x, Compatible x p → Compatible x r → Compatible x q) :
    Boot c p r (f.seq g) where
  go := .seq q.ok h.go k.go
  iso := by
    rw [← e.program.arrow_comp (q := q) h.go k.go, Functor.map_comp]
    have := h.iso; have := k.iso
    infer_instance
  whisk_iso {x} a b := by
    rw [← e.program.arrow_comp (q := q) h.go k.go, whisk_comp _ (d x a b), Functor.map_comp]
    have := h.whisk_iso a (d x a b); have := k.whisk_iso (d x a b) b
    infer_instance

end Boot

lemma boot [RoofLaw] {X : Board M D 1} (r : e.program.Runs X)
    (h : c.test.null (tot r.cube))
    (k : ∀ x (d : ∀ v, Compatible x (r.cube.obj v)), c.test.null (tot (acted _ d))) :
    Boot c (r.cube.obj ⊥) (r.cube.obj ⊤) (X.map bot_le) where
  go := r.go _
  iso := c.test.unit_of_null_cube r.cube h (hom (le_top (a := ⊥)))
  whisk_iso {x} a b := by
    have d v : Compatible x (r.cube.obj v) := by
      rcases vbit v with rfl|rfl
      · exact a
      · exact b
    exact c.test.unit_of_null_cube (acted _ d) (k x d) (hom (le_top (a := ⊥)))

lemma boot_convoy [RoofLaw] {flat} (a : c.Basics flat) {u : Convoy M D 1}
    (h : e.loom.Candidate u) (k : e.Even flat u.fee) :
    Boot c (h.runs.cube.obj ⊥) (h.runs.cube.obj ⊤) (u.board.map bot_le) :=
  have s := a.pulse _ h k h.runs
  boot h.runs (null _ s) (fun _ => acted_null a.toStable _ s)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
