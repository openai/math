module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.DialLab

/-!
# Reading labels on chart spectra

A projection-valued dial supported in the chart gives a continuous
value in the coefficient group: any finite list of the events selected
at a prime is jointly possible. This does not require a priori Boolean
closure of the regular events: we just ask for complements.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Shape Set Filter Topology

variable {k : Type} [Field k]

namespace Canvas.Events

variable {C : Canvas k}

/-- Signal: the dial, with its regular cells appearing on the chart. -/
structure Signal (E : C.Events) (i : Shape) (S : Cof) where
  u : C.Dial
  tests : E.Tests S u
  obs {d} : E.reg S d → ∃ x, C.read i x = u d

namespace Signal

variable {E : C.Events} {i : Shape} {S : Cof} (a : E.Signal i S)

def elt (d) := Classical.epsilon (fun x => C.read i x = a.u d)

theorem read {d} (m : E.reg S d) : C.read i (a.elt d) = a.u d :=
  Classical.epsilon_spec (a.obs m)

def On (p : C.Space i) (d : Set C.K) : Prop := a.elt d ∉ p.asIdeal

theorem isOpen_on (d) : IsOpen {p | a.On p d} :=
  (PrimeSpectrum.basicOpen (a.elt d)).isOpen


theorem compl (p) {d} (m : E.reg S d) : ¬ a.On p d → a.On p dᶜ := by
  intro h k
  have j := p.asIdeal.add_mem k (not_not.mp h)
  have e : a.elt dᶜ + a.elt d = 1 := C.injective _ (by
    rw [map_add, a.read m, a.read (E.compl m), map_one, a.tests.compl m, sub_add_cancel])
  rw [e] at j
  exact p.isPrime.one_notMem j

theorem finite (p) (l : List (Set C.K)) (h : ∀ d ∈ l, E.reg S d ∧ a.On p d) :
    ∃ g, ∀ d ∈ l, g ∈ d := by
  refine a.tests.meets l (fun d m => (h d m).1) ?_
  obtain ⟨x,m,e⟩ : ∃ x, x ∉ p.asIdeal ∧ C.read i x = (l.map a.u).prod := by
    induction l with
    | nil => exact ⟨1,p.isPrime.one_notMem,map_one _⟩
    | cons d l ih =>
      obtain ⟨x,m,e⟩ := ih (fun b k => h _ (List.mem_cons_of_mem _ k))
      obtain ⟨r,t⟩ := h d List.mem_cons_self
      refine ⟨a.elt d * x, ?_, ?_⟩
      · rw [p.isPrime.mul_mem_iff_mem_or_mem]; exact not_or.mpr ⟨t,m⟩
      · rw [map_mul, a.read r, e]; rfl
  rw [← e]
  intro hx
  have hx0 : x = 0 := C.injective _ (hx.trans (map_zero _).symm)
  exact m (hx0.symm ▸ p.asIdeal.zero_mem)

/-- Located in closures of selected cells. -/
def Here (p) (x) := ∀ d, E.reg S d → a.On p d → x ∈ closure (C.proj S '' d)

theorem exists_here (p) : ∃ x, a.Here p x := by
  let I := {l : List (Set C.K) // ∀ d ∈ l, E.reg S d ∧ a.On p d}
  have : Nonempty I := ⟨[], by simp⟩
  let F (l : I) := closure (C.proj S '' {g | ∀ d ∈ l.val, g ∈ d})
  have ind : Directed (· ⊇ ·) F := by
    intro l m
    refine ⟨⟨l.val ++ m.val, ?_⟩, ?_, ?_⟩
    · intro d h
      exact (List.mem_append.mp h).elim (l.property _) (m.property _)
    · exact closure_mono (image_mono fun _ h d k => h d (List.mem_append.mpr (.inl k)))
    · exact closure_mono (image_mono fun _ h d k => h d (List.mem_append.mpr (.inr k)))
  have f (l) : (F l).Nonempty :=
    Set.Nonempty.closure (Set.Nonempty.image _ (a.finite p _ l.property))
  obtain ⟨x,h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F ind f
    (fun _ => isClosed_closure.isCompact) (fun _ => isClosed_closure)
  refine ⟨x, fun d m e => ?_⟩
  have := mem_iInter.mp h ⟨[d],by simp [m,e]⟩
  simpa [F] using this


theorem localize {p x} (h : a.Here p x) {V} (hv : V ∈ 𝓝 x) :
    ∃ d, E.reg S d ∧ a.On p d ∧ closure (C.proj S '' d) ⊆ V := by
  obtain ⟨w,hw,c,j⟩ := exists_mem_nhds_isClosed_subset hv
  obtain ⟨b,m,hy,k⟩ := E.basis isOpen_interior (mem_interior_iff_mem_nhds.mpr hw)
  refine ⟨_,m, ?_, (closure_minimal ?_ c).trans j⟩
  · by_contra no
    have e := h _ (E.compl m) (a.compl p m no)
    have g : x ∈ closure bᶜ :=
      closure_mono (show C.proj S '' (C.proj S ⁻¹' b)ᶜ ⊆ bᶜ from by
        rintro _ ⟨_,d,rfl⟩; exact d) e
    rw [closure_compl] at g
    exact g hy
  · rintro _ ⟨_,d,rfl⟩; exact interior_subset (k d)

/-- Continuous coefficient group value. -/
def value : C(C.Space i, C.GroupAt S) where
  toFun p := (a.exists_here p).choose
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro p V h
    obtain ⟨d,m,e,k⟩ := a.localize (a.exists_here p).choose_spec h
    exact mem_map.mpr ( mem_of_superset ((a.isOpen_on d).mem_nhds e)
      (fun q t => k ((a.exists_here q).choose_spec _ m t)))

theorem here (p) : a.Here p (a.value p) := (a.exists_here p).choose_spec

theorem eq {p x} (h : a.Here p x) : a.value p = x := by
  by_contra ne
  obtain ⟨d,m,e,k⟩ := a.localize (a.here p)
    (isOpen_compl_singleton.mem_nhds (show a.value p ∈ {x}ᶜ from ne))
  exact k (h _ m e) (by rfl)

theorem near (p) {V} (hv : V ∈ 𝓝 (a.value p)) :
    ∃ d, E.reg S d ∧ a.On p d ∧ ∀ g ∈ d, C.proj S g ∈ V := by
  obtain ⟨d,m,e,k⟩ := a.localize (a.here p) hv
  exact ⟨_,m,e, fun _ t => k (subset_closure ⟨_,t,rfl⟩)⟩


theorem on_of_read (p) {d} (m : E.reg S d) {x} (e : C.read i x = a.u d)
    (hx : x ∉ p.asIdeal) : a.On p d := by
  have := C.injective _ ((a.read m).trans e.symm)
  rw [On,this]; exact hx

theorem same (b : E.Signal i S) (e : ∀ d, E.reg S d → a.u d = b.u d) (p) :
    a.value p = b.value p :=
  a.eq fun d m u => b.here p d m (b.on_of_read p m ((a.read m).trans (e d m)) u)

theorem forward {T : Cof} (h : T.val ⊆ S.val) (b : E.Signal i T)
    (e : ∀ d, E.reg S d → a.u d = b.u d) (p) :
    a.value p = C.D.circles.forward h (b.value p) := by
  apply a.eq
  intro d m u
  have v := b.here p d (E.mono m h)
    (b.on_of_read p (E.mono m h) ((a.read m).trans (e d m)) u)
  apply map_mem_closure (C.D.circles.forward h).continuous v
  rintro _ ⟨_,t,rfl⟩; exact ⟨_,t,rfl⟩

end Signal
end Canvas.Events
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
