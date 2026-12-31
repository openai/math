module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Finale
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Via
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Path
import OAI.NumberTheory.Langlands.LatticeModifications.Crossing

/-! Exposing a characteristic shooting route, extending `ArithmeticShtukas.Provenance.Projects`
to any visible face. Approval policy selectable on Shot desks.
Proof of `projects_to` parallels Proof of `projects_direct` there. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Direct

open Supply Travel Emission _root_.CategoryTheory Filter ArithmeticShtukas.Provenance

set_option backward.isDefEq.lazyProjDelta false

section
variable {I : Type} {S : Theme I} {U : UFrame I}
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
  {D : Depot L} {x : Years L S} {F : Face} {r t : Roll S U}

lemma via {i j} {f} (h : Via D x r F i j f)
    (m : ∀ ⦃d n⦄, r d n → d.Covers F → t d n) :
    Via D x t F i j f := by
  classical
  have link {i j} {f} (a : Link D x r F i j f) : Link D x t F i j f := by
    have sub := a.inside.trans a.sub
    refine {a with
      src := m a.src ?_
      dst := m a.dst ?_
      through := ?_ }
    · intro c hc
      obtain rfl := Finset.mem_singleton.mp hc
      exact a.inside
    · intro c hc
      obtain rfl := Finset.mem_singleton.mp hc
      exact sub
    · obtain ⟨n,hn,g⟩ := a.through
      refine ⟨n,m hn ?_,g⟩
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact a.inside
      obtain rfl := Finset.mem_singleton.mp hc
      exact sub
  obtain ⟨_,_,_,a,b,c,d,e⟩ := h
  exact ⟨_,_,_,a,b,link c,link d,e⟩

end

open Rush

variable {E : Type} [Field E] [NumberField E] {g : FieldSetup E}
  {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I}
variable {L : Ac.{0}} [Tensor L] {S : Script}
variable {R : Theme I} {x : Years L R} {V : UFrame J} {b : U.Branch (stage V)}
variable [Serre.Available.{0}]

variable (q : Film l L S)

abbrev printMap (D : Depot L) (V : UFrame J) (G F : Face) (T : J → Terrain l y)
    (W : J → ℝ) :
    (D.hub (q.finalYears W) G (q.finalPad V F T)).C ⟶
      (q.collection D V G F T W).book.C :=
  D.scan (W := V) (Z := fun _ => Rush.frame) (q.finalYears W) (.id _) G _

/-- Flight; then at the variable-width batch, two approved links; then sampling. -/
structure ProjectsTo (D : Depot L) (e : x.Buttons) (d : q.Dials)
    (s : ℕ → ℕ) (G F : Face) (T : J → Terrain l y) (W : J → ℝ)
    (A : Roll (S.theme _) (stage V))
    (k : Shift x b (q.finalYears W)) (i : R.Pad U)
    (r : ℝ) (f : (D.hub x G i).C ⟶ (q.collection D V G F T W).book.C) : Prop where
  path :
    ∃ n, k.Air e (d.finalButtons W) s G i.data n r ∧
      ∃ a, Via D (q.finalYears W) A G (i.roll b n) (q.finalPad V F T) a ∧
        D.dispatch k (q.finalPatch T) G F i (q.finalPad V F T) = D.emit k G i.data n ≫ a
  formula :
    f = D.dispatch k (q.finalPatch T) G F i (q.finalPad V F T) ≫ printMap q D V G F T W
  choir :
    (q.finalYears W).Choir (W := V) (Z := fun _ => Rush.frame) (.id _)
      (d.finalButtons W) s G (q.finalPad V F T).data

variable {q} {D : Depot L} {e : x.Buttons} {d : q.Dials} {s : ℕ → ℕ}
  {G F : Face} {T : J → Terrain l y} {W : J → ℝ} {A : Roll (S.theme _) (stage V)}
  {k : Shift x b (q.finalYears W)} {i : R.Pad U} {r : Face → ℝ}
  {B : R.Patch} {β : TempoBand U} {γ : TempoBand (stage V)}
variable [Theme.GrowLaw] [CableKit]

lemma projects_to (dl : D.BasicLaw) (ne : G.Nonempty)
    (h : q.Finale β γ e d s B F T W k r) (hi : B.Fits β G F i)
    (approve : ∀ ⦃d : Deck (stage V)⦄ ⦃n⦄, d.Under F → (q.finalPatch T).OK d n → d.Covers G → A d n) :
    ProjectsTo q D e d s G F T W A k i (r G) (q.direct D G F T W k i) := by
  have sub := hi.pal.1.trans hi.pal.2
  have c := h.crossing ne sub
  have hr := h.ramp hi
  have hb := c.board hi
  have landed := hb.fits hr
  have v := via_walk dl c.right landed (h.active.pad sub) landed.pal.2 (h.le hi.in_time)
  exact ⟨⟨_, c.air hr hb, _, via v (fun _ _ a => approve a.1.toUnder a.2), rfl⟩,
    rfl, h.active.choir ne sub⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Direct
