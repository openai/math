module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil.AnvilHeat
import OAI.NumberTheory.Langlands.LatticeModifications.LiftBox

/-!
# Workpiece for the variation

Compatibility of vertices, exact shear prescriptions on the owners
and bounds for motion. Reduce swing to constructing such a workpiece
over the arena itself. It yields the required framed families and
paintings after evaluation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {r : S.Reading}

open Exchange

/-- Paired strings. -/
structure Piece (q : l.Quake) (A : Arena p) where
  w (s : Bool) : (q.arenaTags A s).String
  meet {s t i j} (h : Meets (q.arr s) (q.arr t) i j) : (w s).lat i = (w t).lat j
  aux (s t j) : (w s).aux j = (w t).aux j

variable {A : Arena p} {P : Set A.Point}

def startPiece (y : q.Pair) (A : Arena p) : Piece q A where
  w s := (y.string s).map (q.arenaIncl A s)
  meet {s t i j} h := congrArg (q.arenaIncl A s).coset ((sync y s t).2 i j h)
  aux s t j := congrArg (q.arenaIncl A s).coset ((sync y s t).1 j)

def path (y : q.Pair) (Z : Piece q A) (x : A.Point) : q.Pair where
  string s := (Z.w s).map (q.arenaEval x s)
  label := y.label
  compat := ⟨fun j => congrArg (q.arenaEval x false).coset (Z.aux false true j),
    fun _ _ h => congrArg (q.arenaEval x false).coset (Z.meet h)⟩

abbrev tint (q : l.Quake) (r : S.Reading) (A : Arena p) (j) :=
  (q.arenaTags A (r j)).z (q.shape.spot r j)


abbrev Piece.pre (Z : Piece q A) (r : S.Reading) (j) := (Z.w (r j)).prev (q.shape.spot r j)
abbrev Piece.out (Z : Piece q A) (r : S.Reading) (j) := (Z.w (r j)).post (q.shape.spot r j)

def Coated (B : Band q r) (X : q.Loupe r) (Z : Piece q A) (j)
    (a : (q.shape.mark r j).UpperIdx → A0 A) :=
  ∃ f, Pivot (q.shape.mark r j) (tint q r A j) (Z.pre r j) (Z.out r j) f a ∧
    ∀ k, Gauge.Congr (AD A (B.hi ⟨j,k⟩)) (Gauge.map (inc A) (X.frame j)) f

abbrev Recipe (q : l.Quake) (r : S.Reading) (A : Arena p) :=
  ∀ j, (q.shape.mark r j).UpperIdx → A0 A

def Tame (B : Band q r) (y : q.Pair) (P : Set A.Point) (Z : Piece q A) :=
  ∀ ⦃I⦄, Test P B.v I → ∀ s, Tags.String.Box (fun _ => I) (fun _ => B.v)
    ((startPiece y A).w s) (Z.w s)

def Attained (B : Band q r) (X : q.Loupe r) (y : q.Pair) (P : Set A.Point)
    (a : Recipe q r A) :=
  ∃ Z, Tame B y P Z ∧ ∀ j, Coated B X Z j (a j)

variable {B : Band q r} {X : q.Loupe r} {y : q.Pair} {Z : Piece q A} {u : ℝ}

def initial (M : Paint B X y) (A : Arena p) : Recipe q r A :=
  fun j k => ic A (M.a j k)

section map


variable {n : ℕ} {E : Type} {U R U' R' : Type}
  [CommRing U] [CommRing R] [Algebra U R]
  [CommRing U'] [CommRing R'] [Algebra U' R']
  {F : Profile n E} {T : Tags F U R} {T' : Tags F U' R'}

lemma Pivot.string (φ : T.Hom T') {W : T.String} {i f a}
    (h : Pivot (F.step i) (T.z i) (W.prev i) (W.post i) f a) :
    Pivot (F.step i) (T'.z i) ((W.map φ).prev i) ((W.map φ).post i)
      (Gauge.map φ.ambient f) (fun k => φ.base (a k)) := by
  have e : (W.map φ).prev i = φ.coset (W.prev i) := by
    cases i
    · rfl
    · exact (φ.coset_one).symm
  have e' : (W.map φ).post i = φ.coset (W.post i) := by cases i <;> rfl
  rw [e,e']
  exact h.transport φ.base φ.ambient φ.square (φ.z i)
end map

lemma begin_fire (M : Paint B X y) (P : Set A.Point) : Attained B X y P (initial M A) := by
  refine ⟨startPiece y A,fun _ _ _ => .refl ..,fun j => ?_⟩
  have e : Pivot (q.shape.mark r j) (q.readTag r j) (y.prev r j) (y.post r j) (M.f j) (M.a j) :=
    ⟨M.prev j,M.post j⟩
  refine ⟨_, e.string (q.arenaIncl A _), fun k => ?_⟩
  apply (M.agree ⟨j,k⟩).map (inc A)
  intro a h
  change inc A a ∈ AD A _
  simpa using Tags.map_depth A.bound h


lemma Tame.varies (h : Tame B y P Z) (hu : u < B.v) : q.Varies (path y Z) y u := by
  refine ⟨fun _ => rfl,B.v,hu,fun s => ?_⟩
  obtain ⟨f,e⟩ := Tags.Framed.string_surjective (y.string s)
  have hb : Tags.String.Box (AD A) (fun _ => B.v) (f.map (q.arenaIncl A s)).string (Z.w s) := by
    rw [Tags.Framed.map_string,e]
    exact ⟨(h (.inl rfl) s).lat,(h (.inl rfl) s).aux⟩
  obtain ⟨z,hz,hf⟩ := Tags.Framed.exists_perturb (arena_OK ..) (.const pgt.le B.flat) _ _ hb
  refine ⟨f,_,e,Tags.Framed.perturb_box (arena_OK ..).toDepthOK
    (.const pgt.le B.flat) _ hz,fun x => ?_⟩
  rw [Tags.Framed.map_string,hf]
  rfl

lemma Tame.after (h : Tame B y P Z) (x : A.Point) {I J} (ht : Test P B.v I)
    (le : I ≤ Ideal.comap (see x) J) (s) :
    Tags.String.Box (fun _ => J) (fun _ => B.v) (y.string s) ((path y Z x).string s) := by
  let φ := q.arenaEval x s
  have id : φ.comp (q.arenaIncl A s) = Tags.Hom.id _ :=
    Tags.Hom.ext (RingHom.ext (ev_ic x)) (see_inc x)
  have e : ((startPiece y A).w s).map φ = y.string s := by
    rw [startPiece, ← Tags.String.map_comp, id, Tags.String.map_id]
  rw [← e]
  exact ⟨fun j => ((h ht s).lat j).map _ _ φ.square le,
    fun j => ((h ht s).aux j).map _ _ φ.square le⟩


lemma Tame.same (h : Tame B y P Z) {x} (hx : x ∈ P) : path y Z x = y := by
  refine Pair.ext (funext (fun s => ?_)) rfl
  have hb := h.after x (.inr ⟨x,hx,rfl⟩) (J := ⊥) le_rfl s
  exact Tags.String.ext (funext fun j => (Coset.close_bot.mp (hb.lat j)).symm)
    (funext fun j => (Coset.close_bot.mp (hb.aux j)).symm)

lemma Tame.stable (h : Tame B y P Z) (x) : Static y (path y Z x) :=
  static_of_close B.flat ((h.after x (.inl rfl) (see_depth x _) false).lat 0)

lemma see_inc_gauge {n : ℕ} {E : Type} (x : A.Point) (g : Gauge n E (FrameRing p)) :
    Gauge.map (see x) (Gauge.map (inc A) g) = g :=
  congrArg (fun h => Gauge.map h g) (see_inc x)


open _root_.WittVector

/-- Increment on one axis. -/
def dose (B : Band q r) (i) (x : unitBall A.B) :=
  ic A (B.scale i) * teichmuller p x

lemma finish_fire (hu : u < B.v)
    (run : ∀ {A : Arena p} (P : Set A.Point) (y : q.Pair) (M : Paint B X y)
      (δ : S.clock.Osc → unitBall A.B), (∀ x ∈ P, ∀ i, x.eval (δ i) = 0) →
      ∃ a, Attained B X y P a ∧ ∀ i : S.clock.Osc,
        a i.1 (Coord q r i) = initial M A i.1 (Coord q r i) + dose B i (δ i)) :
    Swing B X u := by
  intro y M A δ
  obtain ⟨a,⟨Z,ht,hz⟩,ha⟩ := run {x | ∀ i, x.eval (δ i) = 0} y M δ (fun _ h => h)
  refine ⟨path y Z,ht.varies hu,fun x => ?_,fun x hx => ht.same hx⟩
  choose f hp hc using hz
  have pivot (j) : Pivot (q.shape.mark r j) (q.readTag r j)
      ((path y Z x).prev r j) ((path y Z x).post r j)
      (Gauge.map (see x) (f j)) (fun k => ev x (a j k)) :=
    (hp j).string (q.arenaEval x _)
  have cg (i : S.clock.Osc) : Gauge.Congr (D p (B.hi i))
      (X.frame i.1) (Gauge.map (see x) (f i.1)) := by
    simpa only [see_inc_gauge] using (hc i.1 i.2).map _ (see_depth x _)
  let w i := M.w i + teichmuller p (x.eval (δ i))

  have spec (i : S.clock.Osc) :
      ev x (a i.1 (Coord q r i)) - B.scale i * w i ∈ I q i.1 (B.hi i) := by
    have te : ev x (teichmuller p (δ i)) = teichmuller p (x.eval (δ i)) := by simp [ev]
    simpa [ha i,initial,dose,ev_ic,te,w,mul_add] using M.spec i
  refine ⟨⟨fun h s => (M.stable h s).trans (ht.stable x h s),_,_,
    fun j => (pivot j).pre, fun j => (pivot j).post, cg,w,spec⟩,
    fun i => show (constantCoeff (w i)).val = _ from ?_⟩
  simp only [w,map_add]
  simp [Paint.digit]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil
