module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Blade
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Signal
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Window

/-!
# Beam queries are signals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Analysis.Langlands.Square Filter

abbrev film (p : ℕ) (R : ℝ) (f : Image) {l : ℕ} (i : Fin l) := lit p R f i

namespace Hub

variable {p : ℕ} [Fact p.Prime] {B : Bank} [Basis B] {l : ℕ}
variable {A D : Node p} {R : ℝ} {f g : Image} {H : Hub B p}

namespace Valid
variable (h : Valid H A R f)
include h

lemma read {m : Model B} {v} :
    m.Read (H.query A l R f) v ↔
      ∀ i, m.Read (H.q A (film p R f i)) (fun j => (v j).coeff i) :=
  (h.weave l).read

lemma stable {m : Model B} {v} (hv : m.Read (H.query A l R f) v) (c : Stack p l A.s) :
    m.Read (H.query A l R f) (fun j => c * v j) :=
  hv.yields (hv.cyl.map _) fun _ k =>
    (h.weave l).sees.mpr (h.mul _ c ((h.weave _).sees.mp k))

lemma sheet (l) : Sheet H A (film p R f) (H.query A l R f) :=
  ⟨fun i => h.fit i,(h.weave l).floor,(h.weave l).grade⟩

lemma rises (k : Valid H D R f) (e : Edge A D) :
    Rises e (H.query A l R f) (H.query D l R f) := by
  intro M x y hx hy t
  have sx := hx.mono (h.sheet l).floor
  exact k.read.mpr fun i => (H.transfer e (h.fit i)
    (sx.anchor_post _ (·.coeff i)) (hy.anchor_post _ (·.coeff i)) (fun j => t j i)).mp
      (h.read.mp hx i)

lemma sup (k : Valid H A R g) : Valid H A R (f ⊔ g) := by
  have fits i := (h.fit i).sup (k.fit i) (narrow_slabBand ..) (h.band i) (k.band i)
  have and {X} (x : State B.geo X) (l v) :
      Knows p (H.qc A l R (f ⊔ g)) x v ↔
        Knows p (H.qc A l R f) x v ∧ Knows p (H.qc A l R g) x v := by
    simp only [Knows,qc,lit_sup,(H.glass _).sup_window (h.fit _) (k.fit _) (fits _),
      sees_sup_iff,forall_and]
  refine ⟨fun i => by rw [lit_sup]; exact fits i, fun i => ?_, ?_, ?_⟩
  · rw [lit_sup]; exact (h.band i).sup (k.band i)
  · intro l _ x _ _
    simp only [and]
    rintro ⟨a,b⟩ ⟨c,d⟩
    exact and_and_and_comm.mp ⟨h.folds l x a c, k.folds l x b d⟩
  · intro _ x l c _
    simp only [and]
    exact And.imp (h.mul x c) (k.mul x c)

lemma mono {S} (k : Valid H A S g)
    (e : ∀ i : Fin l, film p R f i ≤ᵐ[rays] film p S g i) :
    H.query A l R f ≤ H.query A l S g :=
  le_by fun _ _ t => h.read.mpr fun i =>
    (k.read.mp t i).mono ((H.glass _).mono (h.fit i) (k.fit i) (e i))

lemma spend (k : Valid H A R g) {c d} (hc : Val A c d)
    (e : ∀ i : Fin l, film p R (g - rate (d*Real.log p)) i ≤ᵐ[rays] film p R f i)
    {m : Model B} {x} (hx : m.Read (H.query A l R f) x) :
    m.Read (H.query A l R g) (fun j => Stack.teich p l c * x j) := by
  apply k.read.mpr
  intro i
  simp_rw [Stack.coeff_teich_mul]
  have hi := hc.pow (p^i.val)
  have ne := mul_nonneg hc.nonneg (logp p).le
  have t := h.read.mp hx i
  have map := H.pulls (k.fit i) hi
  rw [pulls_iff] at map
  have a := e i
  rw [film,lit_sub _ _ _ _ ne,← mul_assoc,← Nat.cast_pow] at a
  have u := t.mono ((H.glass A).mono
    ((k.fit i).fade (mul_nonneg hi.nonneg (logp p).le)) (h.fit i) a)
  rw [map] at u
  exact (read_pull.mp u).2

lemma shade {v : Profile} (hv : IsTap v) (he : ∀ i : Fin l,
    ∀ᵐ x ∂rays, film p R f i x ≤ v x.1)
    (hn : ∀ᵐ a ∂ω, 0 ≤ v a) :
    H.query A l R f ≤ B.shade _ v := by
  refine ((h.weave l).sees (x := (B.shade (pile p l A.s) v).state) (v := id)).mpr ?_
  intro i
  have sv : Sees (B.shade (labOf A.s) v) (B.shade (pile p l A.s) v).state
      (fun x : Stack p l A.s => x.coeff i) := by
    unfold Sees Emit
    rw [← B.shade_prod _ _ hv.reg]
    let L := (pile p l A.s).prod (labOf A.s)
    exact B.push_shade L L hv _
  exact sv.mono (((H.glass _).shade (h.fit i) hv.reg hn _).mp
    ((H.glass _).mono (h.fit i) ((h.fit i).collar hv.reg hn)
      ((he i).mono fun _ k => le_min le_rfl k))).2

end Valid

variable (H)

omit [Basis B] in
lemma hot {u : Profile} {s} (hr : 0 < R) (hu : Pilot u) (hs : 0 < s) :
    ∀ᶠ A in big p, ∃ M, Hot A R u M s ∧ M * R ≤ depthBudget p A.n := by
  have t : Tendsto (fun A => (Nat.card A.s.residue : ℝ)) (big p) atTop := by
    refine tendsto_atTop.2 fun r => (ev_width r).mono fun A h => ?_
    exact h.trans (Real.log_le_self (Nat.cast_nonneg _))
  obtain ⟨M,h⟩ := eventual_permit hu hs hr
  filter_upwards [t.eventually h,ev_budget (M*R)] with _ a b
  exact ⟨_,a,b⟩

lemma ev_valid (hr : 0 < R) (hf : Beam f) :
    ∀ᶠ A in big p, Valid H A R f := by
  induction hf with
  | sharp hu hs => exact (hot hr hu hs).mono fun _ ⟨_,a,b⟩ => H.valid a b
  | sup _ _ ih ik => exact (ih.and ik).mono fun _ ⟨h,k⟩ => h.sup k

lemma query_signal (l : ℕ) (hr : 0 < R) (hf : Beam f) :
    Signal H (film p R f) (fun A => H.query A l R f) :=
  ⟨(H.ev_valid hr hf).mono fun _ h => h.sheet _, (H.ev_valid hr hf).mono fun _ h =>
    (H.ev_valid hr hf).mono fun _ k => h.rises k⟩

lemma product (l) (hr : 0 < R) {u} (hu : Pilot u) {s t} (hs : 0 < s) (ht : 0 < t) :
    ∀ᶠ A in big p, ∀ m : Model B, ∀ x y,
      m.Read (H.query A l R (sharp u s)) x →
      m.Read (H.query A l R (sharp u t)) y →
      m.Read (H.query A l R (sharp u (s+t))) (x*y) := by
  filter_upwards [hot hr hu (lt_min hs ht)] with _ h
  obtain ⟨_,a,b⟩ := h
  exact fun _ _ _ => H.blade_mul (a.mono (min_le_left ..)) (a.mono (min_le_right ..)) b

end Hub
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
