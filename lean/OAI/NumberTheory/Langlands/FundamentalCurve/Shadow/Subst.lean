module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Move

/-!
# Substitution and records
A substitution from B to C lets us pull operators from C to B. A record
also specifies a row placement. See fc:topos:records. Composition, token
pullback, and record laws don't require dependent casts: the token pullback
for a composite is definitionally the composite of the two pullbacks.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow

universe u
variable {W k : Type u} [CommRing k] {P : Pool W}

/-- Identification between two models over the same pool. -/
structure Model.Identification (d e : Model k P) where
  equiv : d.R ≃ₐ[k] e.R
  mem {s} {x} : equiv x ∈ e.onWord s ↔ x ∈ d.onWord s
  move (p : P.Move) (x) : equiv (d.move p x) = e.move p (equiv x)

namespace Model.Identification

variable {d e f : Model k P} (φ : d.Identification e)

theorem mem_symm {s} {y} : φ.equiv.symm y ∈ d.onWord s ↔ y ∈ e.onWord s := by
  rw [← φ.mem, AlgEquiv.apply_symm_apply]

theorem move_symm (p : P.Move) (y) :
    φ.equiv.symm (e.move p y) = d.move p (φ.equiv.symm y) := by
  apply φ.equiv.injective
  rw [φ.move]
  simp

/-- Identity identification. -/
def refl (d : Model k P) : d.Identification d :=
  ⟨AlgEquiv.refl, Iff.rfl, fun _ _ => rfl⟩

/-- Compose identifications. -/
def trans (ψ : e.Identification f) : d.Identification f :=
  ⟨φ.equiv.trans ψ.equiv, ψ.mem.trans φ.mem,
   fun p x => (congrArg ψ.equiv (φ.move p x)).trans (ψ.move p _)⟩

end Model.Identification

namespace Stage

variable {M N L : Type u} {m : M → Model k P} {n : N → Model k P} {l : L → Model k P}

/-- Substitution, covariant on poses and contravariant on operators. -/
structure Subst (B : Stage m) (C : Stage n) where
  index : M → N
  ident (a : M) : (n (index a)).Identification (m a)
  bg {s} {x} : x ∈ C.bg s → (fun a => (ident a).equiv (x (index a))) ∈ B.bg s

variable {B : Stage m} {C : Stage n} {D : Stage l}

namespace Subst

variable (f : B.Subst C)

/-- Identity substitution. -/
def refl (B : Stage m) : B.Subst B :=
  ⟨id, fun _ => .refl _, id⟩

/-- Composite substitution, diagrammatic order. -/
def trans (g : C.Subst D) : B.Subst D :=
  ⟨g.index ∘ f.index, fun a => (g.ident _).trans (f.ident a),
    fun hx => f.bg (g.bg hx)⟩

/-- Token pullback by reindexing seeds. -/
def pull (c : Token n) : Token m where
  wire := c.wire
  seed i a s x := c.seed i (f.index a) s ((f.ident a).equiv.symm x)
  valid {i a _ _} h := by
    obtain ⟨hw,hi,hx⟩ := c.valid h
    exact ⟨hw,hi,(f.ident a).mem_symm.mp hx⟩
  move {i a s x} p h := by
    rw [(f.ident a).move_symm]
    exact c.move _ h
  commute {i a _ _ _ _} hx hy ho := by
    apply (f.ident a).equiv.symm.injective
    rw [map_mul, map_mul]
    exact c.commute hx hy ho

@[simp]
theorem wire_pull (c : Token n) : (f.pull c).wire = c.wire := rfl

@[simp]
theorem pull_refl (B : Stage m) (c : Token m) : (refl B).pull c = c := rfl

@[simp]
theorem pull_trans (g : C.Subst D) (c : Token l) :
    (f.trans g).pull c = f.pull (g.pull c) := rfl

/-- Records have no additional data beyond the row placement. -/
abbrev Record := Place (f.pull ∘ C.color) B.color

theorem nonempty_record : Nonempty f.Record :=
  Place.nonempty_of_large _ _ (fun t => P.size.trans_eq (B.full t).symm)

/-- Composite of records, over the composite substitution. -/
def thenRecord {g : C.Subst D} (p : f.Record) (q : g.Record) : (f.trans g).Record :=
  p.comp (q.relabel f.pull)

/-- Forget the token condition. -/
def wireMove (p : f.Record) : P.Move :=
  ⟨p.emb, fun i =>
    (B.wire _).symm.trans ((congrArg Token.wire (p.label i)).trans (C.wire i))⟩

theorem of_goodAt {i a t c y} (h : (f.pull c).GoodAt i a t y) :
    c.GoodAt i (f.index a) t ((f.ident a).equiv.symm y) := by
  intro s x hx ho
  apply (f.ident a).equiv.injective
  rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
  apply h _ _ _ ho
  change c.seed _ _ _ _
  rw [AlgEquiv.symm_apply_apply]
  exact hx

theorem accept_perm {s a x}
    (hx : C.Accept s (f.index a) x) (e : P.Moveˣ)
    (hc : ∀ i ∈ s, B.color (e.val i) = f.pull (C.color i)) :
    B.Accept (s.map e.val.emb) a ((m a).move e.val ((f.ident a).equiv x)) := by
  intro t y hy
  have htest : C.Good s (f.index a) (t.map e⁻¹.val.emb)
      ((f.ident a).equiv.symm ((m a).move e⁻¹.val y)) := by
    refine ⟨?_, (f.ident a).mem_symm.mpr ((m a).move_mem _ hy.supp), ?_⟩
    · rw [← Place.map_inv_val_val e s]
      exact Finset.map_subset_map.mpr hy.sub
    · intro i hi
      have h := hy.seed (e.val i) (Finset.mem_map.mpr ⟨_,hi,rfl⟩)
      rw [hc i hi] at h
      apply f.of_goodAt
      have hm := h.move hy.supp e⁻¹.val
      rwa [Place.inv_val_val] at hm
  have h := (hx _ _ htest).map (f.ident a).equiv
  rw [AlgEquiv.apply_symm_apply] at h
  simpa only [Model.move_val_inv_val] using h.map ((m a).move e.val)

/-- Partial compatibility on the source word suffices to transport commutations. -/
theorem accept_move {s a x} (hx : C.Accept s (f.index a) x)
    (xs : x ∈ (n (f.index a)).onWord s)
    (p : P.Move) (hc : ∀ i ∈ s, B.color (p i) = f.pull (C.color i)) :
    B.Accept (s.map p.emb) a ((m a).move p ((f.ident a).equiv x)) := by
  obtain ⟨e,he⟩ := p.approximate s
  rw [← Place.map_congr _ he, ← (m a).move_congr ((f.ident a).mem.mpr xs) he]
  exact f.accept_perm hx e (fun i hi => (congrArg B.color (he i hi)).trans (hc i hi))

/-- Pull-push operator families along a row placement. -/
def transport (p : P.Move) : Families n →ₐ[k] Families m :=
  AlgHom.pi (fun a =>
    ((m a).move p).comp
      ((f.ident a).equiv.toAlgHom.comp (Pi.evalAlgHom k _ (f.index a))))

theorem obs_transport {s x} (hx : C.Obs s x)
    (p : P.Move) (hc : ∀ i ∈ s, B.color (p i) = f.pull (C.color i)) :
    B.Obs (s.map p.emb) (f.transport p x) :=
  ⟨B.move p (f.bg hx.bg), fun _ =>
    f.accept_move (hx.accept _) (hx.supp _) p hc⟩

/-- Chart map of a record. -/
def map (p : f.Record) : C.Chart →ₐ[k] B.Chart :=
  ((f.transport (f.wireMove p)).comp C.values).codRestrict B.chartAlg (by
    intro x
    obtain ⟨s,hs⟩ := x.cover
    exact ⟨_, f.obs_transport hs _ (fun i _ => p.label i)⟩)

theorem read_map (p : f.Record) (x : C.Chart) (a : M) :
    B.read a (f.map p x) =
      (m a).move (f.wireMove p) ((f.ident a).equiv (C.read (f.index a) x)) := rfl

theorem map_mem {s x} (hx : x ∈ C.word s) (p : f.Record) :
    f.map p x ∈ B.word (s.map p.emb) :=
  f.obs_transport hx (f.wireMove p) (fun i _ => p.label i)

theorem map_congr {s x} (hx : x ∈ C.word s) {p q : f.Record}
    (h : ∀ i ∈ s, p i = q i) : f.map p x = f.map q x := by
  apply Chart.ext
  intro a
  rw [read_map, read_map]
  exact (m a).move_congr ((f.ident a).mem.mpr (Obs.supp hx _)) h

theorem map_injective (hf : Function.Surjective f.index) (p : f.Record) :
    Function.Injective (f.map p) := by
  intro x y h
  apply Chart.ext
  intro b
  obtain ⟨a,rfl⟩ := hf b
  have he := congrArg (B.read a) h
  rw [read_map, read_map] at he
  exact (f.ident a).equiv.injective ((m a).move_injective _ he)

theorem map_thenRecord (g : C.Subst D) (p : f.Record) (q : g.Record) (x : D.Chart) :
    (f.trans g).map (f.thenRecord p q) x = f.map p (g.map q x) := by
  apply Chart.ext
  intro a
  rw [read_map, read_map, read_map, (f.ident a).move]
  exact (m a).move_mul (f.wireMove p) (g.wireMove q) _

end Subst

variable (B)

/-- Forget colors, keeping wires. -/
def rowMove (p : B.Rows) : P.Move :=
  (Subst.refl B).wireMove p

/-- Row action on chart. -/
def rowMap (p : B.Rows) : B.Chart →ₐ[k] B.Chart :=
  (Subst.refl B).map p

theorem read_rowMap (p : B.Rows) (x : B.Chart) (a : M) :
    B.read a (B.rowMap p x) = (m a).move (B.rowMove p) (B.read a x) := rfl

theorem rowMap_mem {s x} (hx : x ∈ B.word s) (p : B.Rows) :
    B.rowMap p x ∈ B.word (s.map p.emb) :=
  (Subst.refl B).map_mem hx p

theorem rowMap_congr {s x} (hx : x ∈ B.word s) {p q : B.Rows}
    (h : ∀ i ∈ s, p i = q i) : B.rowMap p x = B.rowMap q x :=
  (Subst.refl B).map_congr hx h

theorem rowMap_injective (p : B.Rows) : Function.Injective (B.rowMap p) :=
  (Subst.refl B).map_injective Function.surjective_id p

@[simp]
theorem rowMap_one (x : B.Chart) : B.rowMap 1 x = x :=
  Chart.ext fun a => (m a).move_one _

theorem rowMap_mul (p q : B.Rows) (x : B.Chart) :
    B.rowMap (p * q) x = B.rowMap p (B.rowMap q x) :=
  (Subst.refl B).map_thenRecord (Subst.refl B) p q x

end Stage
end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow
