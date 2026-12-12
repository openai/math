module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoFiber
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoTicket

/-!
# The reader on the measuring family

Here is where Picard–Lefschetz monodromy enters into the separation
argument.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

namespace Reader

variable {K C E D C' E' : Type} [Field K]
    [AddCommGroup C] [Module K C] [AddCommGroup C'] [Module K C']
    [AddCommGroup E] [Module K E] [AddCommGroup E'] [Module K E']
    [AddCommGroup D] [Module K D]

structure Relay (P : Reader K C E D) (P' : Reader K C' E' D)
    (f : C ≃ₗ[K] C') (g : E ≃ₗ[K] E') : Prop where
  pair (c e) : P'.R (f c) (g e) = P.R c e
  write (c) : P'.W (f c) = g (P.W c)
  quot (e) : P'.q (g e) = P.q e

variable {P : Reader K C E D} {P' : Reader K C' E' D}

lemma Relay.symmetry {f : C ≃ₗ[K] C} {g : E ≃ₗ[K] E}
    (h : P.Relay P f g) : P.Symmetry 1 f g .id :=
  ⟨one_ne_zero,g.surjective,fun c e => (h.pair c e).trans (one_mul _).symm,h.write,h.quot⟩

open Module Matrix

lemma Relay.cross {f : C ≃ₗ[K] C'} {g : E ≃ₗ[K] E'}
    (h : P.Relay P' f g)
    {U F T : Type} [DecidableEq U] [DecidableEq F] [DecidableEq T]
    [Fintype U] [Fintype F] [Fintype T]
    {b : Basis (U ⊕ F ⊕ T) K C} {b' : Basis (U ⊕ F ⊕ T) K C'}
    (hb : ∀ i, b' i = f (b i)) {a : K} {A : GL (U ⊕ F ⊕ T) K} {d}
    (s : P'.Sym b' a A d) : P.Sym b a A d := by
  obtain ⟨x,y,s,m⟩ := s
  let p := f.symm.conj x
  let q := g.symm.conj y
  have hp c : f (p c) = x (f c) := f.apply_symm_apply _
  have hq e : g (q e) = y (g e) := g.apply_symm_apply _
  refine ⟨p,q,⟨s.nz,g.symm.surjective.comp (s.surj.comp g.surjective),?_,?_,?_⟩,?_⟩
  · intro c e
    rw [← h.pair,hp,hq,s.pair,h.pair]
  · intro c
    apply g.injective
    rw [hq,← h.write, hp, s.write,h.write]
  · intro e
    rw [← h.quot,hq,s.quot,h.quot]
  · have : b' = b.map f := by ext; simp [hb]
    subst b'
    ext i j
    rw [← m,LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Basis.map_apply, ← hp]
    simp

end Reader

namespace TameFamily

open Betti Cell Curves Function

variable {F : Farm} {G : TameFamily F} {a : G.good}
    {k : Type} [Field k] {s : k →+* ℂ}

/-! ### Endpoint reader -/

namespace Station

variable {K : Cube (Fin F.n) ⥤ SchFT k}
    (z : Station s K a) (B : G.Host s)
    (R : Type) [Field R]

lemma act_pack [HBFinite] (g : Gauge s) (x) :
    g.actB _ _ (z.frame.panel.pack ℂ F.r (Sp.pt s) x) =
      z.frame.panel.pack ℂ F.r (Sp.pt s) (g.relative _ _ x) := by
  obtain ⟨x,rfl⟩ := (pairB (Sp.pt s) ℂ F.r z.j).surjective x
  rw [g.relative_pairB,z.frame.panel.pack_pairB,z.frame.panel.pack_pairB,g.actB_pull]

variable [Cube.BettiPair]

def encode : G.Inp R a ≃ₗ[R] (Cube.cell K).HB (Sp.pt s) R F.r :=
  LinearEquiv.ofBijective _ (z.frame.code_bijective R F.r z.eqn)

lemma encode_def (c) :
    z.encode R c = z.frame.panel.pack R F.r (Sp.pt s) (z.edge R c) := rfl

lemma act_encode [HBFinite] (g : Gauge s) (c) :
    g.actB _ _ (z.encode ℂ c) = z.encode ℂ (z.inpAct g c) := by
  rw [encode_def,encode_def,act_pack,edge_inpAct]

lemma cast_encode (c) :
    (Cube.cell K).castB (Sp.pt s) F.r ℚ ℂ (z.encode ℚ c) =
      z.encode ℂ (G.castInp ℚ ℂ a c) := by
  rw [encode_def,encode_def,edge_castInp]
  exact z.frame.panel.postS_packS ..

variable {R}

def reader (d : G.Dial R) :
    Reader R ((Cube.cell K).HB (Sp.pt s) R F.r) (G.Van R a) (G.Env R) where
  R := d.pair a ∘ₗ (z.encode R).symm
  W := G.send R a ∘ₗ (z.encode R).symm
  q := G.save R a

lemma R_encode (d : G.Dial R) (c e) :
    (z.reader d).R (z.encode R c) e = d.pair a c e := by simp [reader]

lemma W_encode (d : G.Dial R) (c) :
    (z.reader d).W (z.encode R c) = G.send R a c :=
  congrArg (G.send R a) ((z.encode R).symm_apply_apply c)

variable [AnRegular] [Poincare]

include B in
lemma reader_exact (hr : RichRestriction) (d : G.Dial ℚ) : (z.reader d).Exact where
  q_W _ := (exact_δH_πH ℚ _ F.up _).mpr ⟨_,rfl⟩
  ker_W _ := d.detect z.regular (z.rich B hr) (z.nonsingular ℚ) _

include B in
lemma W_ne_zero (hr : RichRestriction) (d : G.Dial ℚ)
    (c : (Cube.cell K).HB (Sp.pt s) ℤ F.r) (h : Bright c) :
    (z.reader d).W ((Cube.cell K).castB (Sp.pt s) F.r ℤ ℚ c) ≠ 0 := by
  obtain ⟨u,eu⟩ := (z.encode ℚ).surjective ((Cube.cell K).castB (Sp.pt s) F.r ℤ ℚ c)
  rw [← eu,W_encode,Ne,d.send_zero z.regular (z.rich B hr)]
  intro hu
  apply (bright_iff c).mp h
  apply (singleB (Sp.pt s) ℚ F.r z.Y).injective
  have h := z.frame.origin_code z.eqn ℚ F.r u
  change singleB _ _ _ _ (pullB _ _ _ _ (z.encode ℚ u)) =
    z.abs ℚ F.r (G.rootMap ℚ a u) at h
  rw [eu,hu,map_zero] at h
  rw [map_zero]
  exact h

variable [HBFinite]

include B in
lemma reader_bc {d : G.Dial ℚ} {f : G.Dial ℂ} (h : d.Up f) :
    (z.reader d).BC (z.reader f) ((Cube.cell K).castB (Sp.pt s) F.r ℚ ℂ)
      (G.castVan ℚ ℂ a) (G.castEnv ℚ ℂ) where
  bci := isBaseChange_castB ..
  bcj := z.bc_van B
  bck := G.bc_env
  quot _ := G.save_cast ..
  pair c _ := by
    obtain ⟨u,rfl⟩ := (z.encode ℚ).surjective c
    rw [cast_encode,R_encode,R_encode,h.pair z.regular]
  write c := by
    obtain ⟨u,rfl⟩ := (z.encode ℚ).surjective c
    rw [cast_encode,W_encode,W_encode,send_cast]

lemma reader_symmetry [KunB] (d : G.Dial ℂ) (g : Gauge s) :
    (z.reader d).Symmetry (g.chi ^ F.r) (g.actB _ _) (z.vanAct B g) (B.envAct g) where
  nz := pow_ne_zero _ g.chi_ne_zero
  surj := (z.vanAct_bijective B g).2
  pair c _ := by
    obtain ⟨u,rfl⟩ := (z.encode ℂ).surjective c
    rw [act_encode,R_encode,R_encode,pair_act]
  write c := by
    obtain ⟨u,rfl⟩ := (z.encode ℂ).surjective c
    rw [act_encode,W_encode,W_encode,send_act]
  quot := z.save_act B g

end Station

/-! ### Ticket -/

namespace Ticket

variable (T : G.Ticket)

section

variable [Algebra ℚ k] {x : k} {z : T.base.plane} (h : s x = (z:ℂ))

def stop : Station s (T.stage.fibers x) (T.g z) :=
  ⟨T.there h,T.g_there h⟩

end

abbrev start := T.stop T.stage.based

lemma finite [HBFinite] :
    Module.Finite ℚ (G.Van ℚ T.g₀) :=
  T.start.finite G.hostRat

include T in
lemma dials [AnRegular] [Poincare] [HBFinite]
    (hr : RichRestriction) (v : F.Vanish) :
    ∃ d : G.Dial ℚ, ∃ f : G.Dial ℂ, d.Up f :=
  T.start.dials G.hostRat hr v

variable [Cube.BettiPair] [StiffGeometry] [AnRegular] [Poincare]
    {R : Type} [Field R]

abbrev reader (d : G.Dial R) :
    Reader R (T.stage.hereB R) (G.Van R T.g₀) (G.Env R) :=
  T.start.reader d

lemma relay [Algebra ℚ k] {x : k} {z : T.base.plane} (h : s x = (z:ℂ))
    (d : G.Dial R) (γ : πpath T.base.anchor z) :
    (T.reader d).Relay ((T.stop h).reader d) (T.stage.walk R s x h γ) (T.move R γ) := by
  unfold πpath at γ
  induction γ with
  | mk p =>
    have w v : T.stage.walk R s x h (.mk p) (T.start.encode R v) =
        (T.stop h).encode R (subPull R _ (route_outer (p.map T.g.continuous)) _ v) :=
      T.walk_code h R p v
    constructor
    · intro c e
      obtain ⟨u,rfl⟩ := (T.start.encode R).surjective c
      rw [w,reader,Station.R_encode,Station.R_encode]
      exact d.pair_route T.start.regular (T.stop h).regular _ _ _
    · intro c
      obtain ⟨u,rfl⟩ := (T.start.encode R).surjective c
      rw [w,reader,Station.W_encode,Station.W_encode]
      exact G.send_route ..
    · exact fun e => G.packet.π_tr ..

abbrev walk (R : Type) [Field R] (γ : T.base.Loop) : T.stage.hereB R ≃ₗ[R] T.stage.hereB R :=
  T.stage.walk R _ _ T.stage.based γ

abbrev castMark : T.stage.hereB ℤ →ₗ[ℤ] T.stage.hereB ℚ :=
  (T.stage.atPt _).castB _ _ ℤ ℚ

lemma separate (d : G.Dial ℚ) (sharp : T.Sharp) (hr : RichRestriction)
    (c : T.stage.hereB ℤ) (h : Bright c) (e)
    (he : ∀ γ : T.base.Loop, (T.reader d).R (T.walk ℚ γ (T.castMark c)) e = 0) :
    e = 0 := by
  refine (T.reader d).separate (T.start.reader_exact G.hostRat hr d) (T.walk ℚ) ?_
    (T.move ℚ) sharp (fun γ => (T.relay _ d γ).pair) (fun γ => (T.relay _ d γ).write)
    (T.castMark c) (T.start.W_ne_zero G.hostRat hr d c h) e he
  intro p q
  refine ⟨q.trans p.symm, fun x => ?_⟩
  rw [walk, walk, ← Stage.walk_loop]
  simp [walk]

end Ticket

end TameFamily

end OAI.NumberTheory.Transcendence.MumfordTate.M
