module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.StandardCanvas
public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.System.Chords

/-!
# Bands on the standard span: the system of stage coefficient groups
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open CategoryTheory Sites Shape TopologicalSpace

variable {k : Type} [Field k]

/-- Type synonym with discrete topology. -/
def Chop (G : Type) := G

namespace Chop

variable {G : Type}

instance [Group G] : Group (Chop G) := inferInstanceAs (Group G)
instance : TopologicalSpace (Chop G) := ⊥
instance : DiscreteTopology (Chop G) := ⟨rfl⟩

def of [Group G] : G →* Chop G := MonoidHom.id G

def eval [Group G] [TopologicalSpace G] : Chop G →ₜ* G :=
  ⟨MonoidHom.id G, continuous_of_discreteTopology⟩

end Chop

namespace Canvas
variable (C : Canvas k)

abbrev Delta := Chop C.K
abbrev GroupAt (S : Cof) := C.D.circles.GroupAt S.val
abbrev proj (S : Cof) := C.D.circles.proj S.val

abbrev Band : Shape → Type
  | left | mid _ => C.Delta
  | right S => C.GroupAt S

instance : (i : Shape) → Group (C.Band i)
  | left | mid _ => inferInstanceAs (Group C.Delta)
  | right S => inferInstanceAs (Group (C.GroupAt S))

instance : (i : Shape) → TopologicalSpace (C.Band i)
  | left | mid _ => inferInstanceAs (TopologicalSpace C.Delta)
  | right S => inferInstanceAs (TopologicalSpace (C.GroupAt S))

instance : (i : Shape) → IsTopologicalGroup (C.Band i)
  | left | mid _ => inferInstanceAs (IsTopologicalGroup C.Delta)
  | right S => inferInstanceAs (IsTopologicalGroup (C.GroupAt S))

instance : (i : Shape) → MetrizableSpace (C.Band i)
  | left | mid _ => inferInstanceAs (MetrizableSpace C.Delta)
  | right S => inferInstanceAs (MetrizableSpace (C.GroupAt S))

def pi : (i : Shape) → C.K →* C.Band i
  | left | mid _ => Chop.of
  | right S => (C.proj S).toMonoidHom

theorem onto (i) : Function.Surjective (C.pi i) := by
  cases i
  · exact fun x => ⟨x,rfl⟩
  · exact fun x => ⟨x,rfl⟩
  · exact C.D.circles.proj_surjective _

/-- Map of coefficient bands (ignoring motion times and deck twists). -/
def send : {i j : Shape} → ok i j → C.Band i →ₜ* C.Band j
  | left,left,_ | mid _,left,_ | mid _,mid _,_ => .id C.Delta
  | mid _,right S,_ => (C.proj S).comp Chop.eval
  | right _,right _,h => C.D.circles.forward h
  | left,mid _,h | left,right _,h | right _,left,h | right _,mid _,h => False.elim h

@[simp] theorem send_pi {i j : Shape} (h : ok i j) (x) :
    C.send h (C.pi i x) = C.pi j x := by
  cases i <;> cases j <;> first | rfl | cases h

theorem send_onto {i j : Shape} (h : ok i j) :
    Function.Surjective (C.send h) := by
  intro y
  obtain ⟨x,rfl⟩ := C.onto j y
  exact ⟨_,C.send_pi h x⟩

theorem send_id {i} (h : ok i i) (x) : C.send h x = x := by
  obtain ⟨_,rfl⟩ := C.onto i x
  exact C.send_pi h _

abbrev band : Record.System.Groups (fun i : Action C.K => C.Band i.obj.obj) where
  send f := C.send f.base.base.ok
  id _ := C.send_id _
  comp {i _ _} _ _ x := by
    obtain ⟨_,rfl⟩ := C.onto i.obj.obj x
    simp

abbrev Space (i : Shape) := PrimeSpectrum (C.stage i).Chart

abbrev Plan {i j : Shape} (f : C.Arrow i j) := (C.system.map f).Plan

abbrev image {i j : Shape} (f : C.Arrow i j) (p : C.Plan f) :
    C(C.Space i, C.Space j) :=
  spaceMap ((C.system.map f).run p)

theorem dense {i j : Shape} (f : C.Arrow i j) (p : C.Plan f) :
    DenseRange (C.image f p) :=
  (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
    (coeff ((C.system.map f).run p)).toRingHom).mpr
    (le_trans ((RingHom.injective_iff_ker_eq_bot _).mp (C.map_injective f p)).le bot_le)

/-- Haar labels. The unary label is supplied for each mixed placement
of a standard chart in a middle chart (using a fixed reference row in each
standard chart); `left` is covariance in the middle chart including the
`K` correction. Ratios extend across right charts with `right`. These are
the only phase identities required. -/
structure Phases where
  unary {S T} (f : C.Arrow (mid S) (right T)) :
    C.Plan f → C(C.Space (mid S), C.GroupAt T)
  ratio {S T} (f : C.Arrow (right S) (right T)) :
    C.Plan f → C(C.Space (right S), C.GroupAt T)
  left {R S T} (f : C.Arrow (mid R) (mid S)) (g : C.Arrow (mid S) (right T)) (p q x) :
    unary (f ≫ g) (C.system.composePlan rfl p q) x =
      unary g q (C.image f p x) * C.proj T f.tag
  right {R S T} (f : C.Arrow (mid R) (right S)) (g : C.Arrow (right S) (right T)) (p q x) :
    unary (f ≫ g) (C.system.composePlan rfl p q) x =
      ratio g q (C.image f p x) * C.D.circles.forward g.base.base.ok (unary f p x)

namespace Phases

variable {C} (a : C.Phases)

/-- Combined labels. -/
def val : {i j : Shape} → (f : C.Arrow i j) → C.Plan f → C(C.Space i, C.Band j)
  | .left,.left,f,_ | mid _,.left,f,_ | mid _,mid _,f,_ => .const _ (Chop.of f.tag)
  | mid _,.right _,f,p => a.unary f p
  | .right _,.right _,f,p => a.ratio f p
  | .left,mid _,f,_ | .left,.right _,f,_ | .right _,.left,f,_ | .right _,mid _,f,_ =>
      False.elim f.base.base.ok

theorem compose_mid {S} {j l} (f : C.Arrow (mid S) j) (g : C.Arrow j l) {h}
    (e : f ≫ g = h) (p q x) :
    a.val h (C.system.composePlan e p q) x =
      a.val g q (C.image f p x) * C.band.send g (a.val f p x) := by
  subst h
  cases j <;> cases l <;> try rfl
  all_goals try exact False.elim g.base.base.ok
  · exact a.left ..
  · exact a.right ..


theorem compose {i j l} (f : C.Arrow i j) (g : C.Arrow j l) (p q x) :
    a.val (f ≫ g) (C.system.composePlan rfl p q) x =
      a.val g q (C.image f p x) * C.band.send g (a.val f p x) := by
  have : ∃ S, Nonempty (C.Arrow (mid S) i) := by
    cases i
    · obtain ⟨S⟩ := (inferInstance : Nonempty Cof)
      exact ⟨S,⟨arrow _ trivial 1 1⟩⟩
    · exact ⟨_,⟨𝟙 _⟩⟩
    · rename_i S; exact ⟨S,⟨arrow _ (Set.Subset.refl _) 1 1⟩⟩
  obtain ⟨S,⟨u⟩⟩ := this
  let r : C.Plan u := (C.trans u).plan
  refine (C.dense u r).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun y => ?_
  let s := C.system.composePlan (f := u) (g := f) rfl r p
  have m : C.image (u ≫ f) s y = C.image f p (C.image u r y) := by
    unfold image s Record.System.composePlan
    rw [(C.system.comp u f).run]
    rfl
  apply mul_right_cancel (b := C.band.send (f ≫ g) (a.val u r y))
  rw [← a.compose_mid u _ rfl]
  have e := a.compose_mid (u ≫ f) g (Category.assoc ..) s q y
  rw [m, a.compose_mid u f rfl, map_mul] at e
  rw [mul_assoc, C.band.comp f g (a.val u r y)]
  exact e

/-- Chords, giving complete transport coherence. -/
def chords : C.system.Chords C.band where
  val f := a.val f
  compose f g := a.compose f g

end Phases
end Canvas
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
