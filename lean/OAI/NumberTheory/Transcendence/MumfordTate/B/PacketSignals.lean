module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketWave
public import OAI.NumberTheory.Transcendence.Deep.Vertical.Flavor

/-!
# Pole estimates of the signals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B
open Matrix
open Deep MeasureET Curves L Arith.Local

variable {T F U : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
    [Fintype U] [DecidableEq U] {C : Core T F} {ρ : GQ →* GL T ZHat}
    {R : TraceRep C ρ} {p : Nat.Primes} {l : ℕ} [NeZero l]
    {m j : ℕ} {K : ℝ}

local notation "G" => PX.BTGauss p l
local notation "E" => F ⊕ T
local notation "𝕄" => Matrix E E G

abbrev Seed.alphabet (u : Seed R p) (g : Event R p) : PX.XRoot p := u.x g

namespace Test

variable (s : Test p T U) (d : Offset s.c s.α K m) (u : Seed R p)
    (P : Table R p l) {A : Cover C.line} (S : Stamp R p m j A)

abbrev cloud := (s.family d u P S).cloud

lemma ev_C (g : Event R p) (a) : (s.cloud d u P S).ev g (Polynomial.C a) =
    (PX.window p l).φ (u.w g) (S.sheet g a) :=
  (PX.window p l).ev_C (u.w g) (S.sheet g).toRingHom a

lemma ev_X (g : Event R p) : (s.cloud d u P S).ev g Polynomial.X =
    (u.e g).t (integers (PX.C p)) l :=
  (PX.window p l).ev_X (u.w g) (S.sheet g).toRingHom

lemma scalar (g : Event R p) : (s.cloud d u P S).scalar g = (u.alphabet g).eval l := by
  ext a
  rw [Cloud.scalar,RingHom.comp_apply,RingHom.comp_apply,s.ev_C,AlgHom.commutes]
  exact ((PX.window p l).φ_restrict (u.w g) _ ((u.alphabet g).norm_eval l)
    ((u.alphabet g).eval_Xk l) a).symm

open PX.Disc

omit [DecidableEq F] [NeZero l] in
lemma wave_pole {D : PX.Disc p l G} {J b} (H : PX.Probe p → 𝕄)
    (h : ∀ i j, D.Pole J b (fun σ => H σ i j)) (i) :
    D.Pole J b (fun σ => s.wave d (H σ) i) := by
  have mul (f) (q : ℚ) (hf : D.Pole J b f) :
      D.Pole J b (fun σ => algebraMap _ G q * f σ) := by
    conv => arg 3; rw [← zero_add b]
    exact (Growth.rat q).mul hf
  have sum {I : Type} [Fintype I] (f : I → PX.Probe p → G)
      (hf : ∀ i, D.Pole J b (f i)) : D.Pole J b (fun σ => ∑ i, f i σ) := by
    simpa [← Finset.sum_apply] using Growth.sum (s := Finset.univ) (fun i _ => hf i)
  have hp i : D.Pole J b (fun σ => s.pulse d (H σ) i) := by
    refine mul _ d.u (sum (fun j σ => H σ i j * s.column F G j) (fun j => ?_))
    have hc : D.Pole J 0 (fun _ => s.column F G j) := by
      rw [← congrFun (s.map_column (algebraMap ℚ G)) j]
      exact Growth.rat _
    exact (h i j).mul hc
  cases i with
  | inl i => exact (hp (.inl i)).neg
  | inr i => exact (sum _ (fun j => mul _ (s.S.q (freeRow i) j) (hp (.inr j)))).neg

end Test

lemma Correct.hasPoles [PX.Jumps] {P : Table R p l} {X : Sys ⊥ T} {r : Reader R p}
    (h : Correct X r P) (u : Seed R p) (s : Test p T U) :
    ∃ b : ℕ, ∀ {m K} (d : Offset s.c s.α K m) {A j} (S : Stamp R p m j A),
      (s.cloud d u P S).HasPoles b := by
  obtain ⟨b,hb⟩ := h.pole
  refine ⟨b,?_⟩
  intro m K d A j S g
  obtain ⟨τ⟩ : Nonempty (PX.Probe p) := inferInstance
  obtain ⟨γ,rfl⟩ := (R.bijective_change (TracePt.probe _ τ)).surjective g
  let xs : RootsOf p PX.Xd := u.x γ
  let ev (σ : PX.Probe p) : Event R p := R.changePt (TracePt.probe _ σ) γ
  have he σ : u.alphabet (ev σ) = σ.roots xs := u.x_change (TracePt.probe _ σ) γ
  refine ⟨{
    Z := PX.disc l xs
    jump := PX.disc_jump l xs
    event := ev
    sheet := Sol.equivAlgHom (A.fiberEquiv _ (PX.good _ PX.transcendental_Xd) (S.route γ))
    scalar := ?_
    θ := ?_
    eps := ?_
    shift := ?_
  },τ,rfl⟩
  · intro σ
    rw [s.scalar,he]
    exact (σ.roots xs).eval_Xk _
  · intro σ a
    rw [s.ev_C,S.sheet_ι]
    change (PX.window p l).θ _ = _
    rw [N.Window.θ_φ]
    exact S.changePt _ _ _
  · have he' (σ : PX.Probe p) : u.e (ev σ) = σ.cyclo (u.e γ) :=
      u.e_change (TracePt.probe _ σ) γ
    simp_rw [s.ev_X,he']
    exact PX.disc_t ..
  · intro i
    change (PX.disc l xs).Pole C.line.d b
      (fun σ => s.wave d (P (ev σ) (u.alphabet (ev σ))) i)
    simp_rw [he]
    exact s.wave_pole d _ (hb γ xs) _

end OAI.NumberTheory.Transcendence.MumfordTate.B
