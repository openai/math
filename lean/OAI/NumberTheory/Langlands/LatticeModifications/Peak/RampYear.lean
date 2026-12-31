module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Legacy
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reader

/-!
# The upper station and ramp for legacy import

Roles are genuinely part of this import: **both** slots' test roles
must fit in the upper test roles. The upper station resets ordinary
knobs for apertures (except preserves any batch gate). In particular
trims to sequences with spare roles at each outer index.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Filter


variable {I : Type} {B : Machine I} {D D' : Type}

namespace Turret

variable (R : Turret)

@[instance_reducible]
def station (s : Station I) : Station (R.Year I) where
  U := R.frame s.U
  K := s.K ∘ Prod.snd
  s := s.s ∘ Prod.snd
  F := s.F
  batch := s.batch
  trim A := ∀ᶠ t in R.U.f, RoleSpare s.U (A ∘ Prod.mk t)

@[instance_reducible]
def wharf (w : Wharf B) : Wharf (R.machine B) where
  st := R.station w.st
  region y := w.region y.2
  roles y := w.roles y.2

@[instance_reducible]
def stamp (x : Stamp B) : Stamp (R.machine B) where
  mark y := x.mark y.2
  aux y := x.aux y.2

theorem snd (V : UFrame I) : Tendsto Prod.snd (R.frame V).f V.f :=
  (R.U.prodSnd V).tendsto

variable {R} {s : Station I}

theorem allowed_up {A} (h : Allowed s.U s.K s.F A) :
    Allowed (R.station s).U (R.station s).K s.F (A ∘ Prod.snd) :=
  ⟨(R.snd _).eventually h.valid, (R.snd _).eventually h.fits⟩

theorem allowed_out {A} (h : Allowed (R.station s).U (R.station s).K s.F A) :
    ∀ᶠ t in R.U.f, Allowed s.U s.K s.F (A ∘ Prod.mk t) :=
  (((UFrame.eventually_prod _).mp h.valid).and
    ((UFrame.eventually_prod _).mp h.fits)).mono fun _ e => ⟨e.1,e.2⟩

variable {V : UFrame I}

theorem buffered_up {p A} (h : Buffered V p A) :
    Buffered (R.frame V) p (A ∘ Prod.snd) := by
  obtain ⟨f,t,e⟩ := h
  exact ⟨f,t,(R.snd _).eventually e⟩

theorem buffered_out {p A} (h : Buffered (R.frame V) p A) :
    ∀ᶠ t in R.U.f, Buffered V p (A ∘ Prod.mk t) := by
  obtain ⟨f,t,e⟩ := h
  exact ((UFrame.eventually_prod _).mp e).mono fun _ x => ⟨f,t,x⟩

theorem normal {x : Stamp B} (hx : x.Normal s) :
    (R.stamp x).Normal (R.station s) where
  allowed := allowed_up hx.allowed
  mark := (R.snd _).eventually hx.mark
  spare := buffered_up hx.spare
  factor := hx.factor.comp (R.snd _)

theorem final {x : Stamp B} (hx : x.Final s) :
    (R.stamp x).Final (R.station s) := by
  refine ⟨normal hx.1,fun A a b => (UFrame.eventually_prod _).mpr ?_⟩
  filter_upwards [allowed_out a, buffered_out b.batchSpare, buffered_out b.roleSpare] with _ c d e
  exact hx.2 _ c ⟨d,e⟩

end Turret

structure WharfLe (v w : Wharf B) : Prop where
  uf : w.st.U = v.st.U
  eq_K : w.st.K = v.st.K
  sub : v.st.F ⊆ w.st.F
  roles : ∀ᶠ i in w.st.U.f, v.roles i ⊆ w.roles i
  region : ∀ᶠ i in w.st.U.f, v.region i ≤ w.region i

namespace WharfLe

variable {v w : Wharf B}

theorem allowed (g : WharfLe v w) {A} (a : Allowed v.st.U v.st.K v.st.F A) :
    Allowed w.st.U w.st.K w.st.F A := by
  rw [g.uf,g.eq_K]
  exact ⟨a.valid,a.fits.mono fun _ h => h.enlarge g.sub⟩

theorem usage (g : WharfLe v w) {A} (a : Usage v.st.U v.st.K v.st.F v.roles A) :
    Usage w.st.U w.st.K w.st.F w.roles A := by
  refine ⟨g.allowed a.toAllowed,?_,?_,?_⟩
  · rw [g.uf]; exact a.regular
  · have h := a.roles
    rw [← g.uf] at h
    exact (h.and g.roles).mono fun _ p _ m => p.2 (p.1 _ m)
  rw [g.uf]
  exact a.spare

variable {R : Turret} [AddCommGroup D] [AddCommGroup D'] (l : Legacy R B D D')

theorem roles_up (g : WharfLe v w) {A} (a : Usage v.st.U v.st.K v.st.F v.roles A) :
    Usage (R.frame w.st.U) (w.st.K ∘ Prod.snd) w.st.F (w.roles ∘ Prod.snd) (A ∘ Prod.snd) := by
  have b := g.usage a
  exact ⟨Turret.allowed_up (s:=w.st) b.toAllowed,(R.snd _).eventually b.regular,
    (R.snd _).eventually b.roles,
    ⟨Turret.buffered_up b.spare.batchSpare,Turret.buffered_up b.spare.roleSpare⟩⟩

theorem use_sheet (p : Sheet B.N D) : (l.sheet p).box.use = p.box.use ∘ Prod.snd := rfl

theorem weight_sheet (p : Sheet B.N D) :
    weight (R.machine B) (l.sheet p).box = weight B p.box ∘ Prod.snd := rfl

theorem parcel (g : WharfLe v w) {p : Sheet B.N D} (a : Parcel B v.st v.roles p) :
    Parcel (R.machine B) (R.station w.st) (R.wharf w).roles (l.sheet p) := by
  let snd : Tendsto Prod.snd (R.station w.st).U.f v.st.U.f := by
    rw [← g.uf]
    exact R.snd _
  have u := (use_sheet l p).symm ▸ g.roles_up (R:=R) a.usage
  refine ⟨⟨?_,u.toAllowed,snd.eventually a.term⟩,u,?_⟩
  · have d := a.approaches
    exact ⟨d.supports.mono g.sub,(snd.eventually d.current).mono fun _ h => h.mono g.sub,
      snd.eventually d.le,d.tendsto.comp snd⟩
  · rw [weight_sheet]
    obtain ⟨n,h⟩ := a.bound
    exact ⟨n,snd.eventually h⟩

theorem uses (g : WharfLe v w) {p q} {f : MX B p q}
    (a : f.Uses v.st.U v.region) :
    (l.act f).Uses (R.station w.st).U (R.wharf w).region := by
  rw [← g.uf] at a
  exact ((R.snd _).eventually (a.and g.region)).mono fun _ e _ k l =>
    (e.1 _ k l).mono e.2

end WharfLe

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
