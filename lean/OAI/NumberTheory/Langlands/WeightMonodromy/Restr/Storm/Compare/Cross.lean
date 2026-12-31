module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Compare.Laws
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.ChamberClosure
import all OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Skin.PatchOrd
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Skin.PatchWedge
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Skin.PatchWild
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Strike
import OAI.NumberTheory.Langlands.BTBasic

/-!
# Comparisons from matching ramps and sharp overlap

Use the same chamber and patch argument as in the restriction machine.
In the ordinary case read the reverse comparison in both orders.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

open Real Packet Thick

variable {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
  {A : Source s Ω D}

namespace Compare

variable {v : FinPlace P} {E F : Band K.G}

local notation "Ph" => r.phase v

/-- Ordinary bands as a cluster at every nonnegative order.
Use a period as span, not just the short span of Request.world. -/
private lemma Pair.cluster (p : Pair r v E F) {b : ℝ} (hb : 0 ≤ b) :
    ∃ n,
      (Ph).Cluster E.left n b (Ph).L (E.profile b) (F.profile b) ∧
      (Ph).Exact n (Ph).L (E.profile b) (F.profile b) ∧
      Patch.Stock Ph n (Ph).L ∧
      Skin.Strip Ph E.left n (E.profile b) (F.profile b) E.right := by
  let w : World Unit Unit K.G := {
    n := fun _ => 1
    addr := fun _ => none
    L := fun _ => (Ph).L
    frob := fun _ => Equiv.mulLeft ((r.basePlace v).arFrob ℚ)
    ordinary := Set.univ
    span := (Ph).L
  }
  have hp := r.label_valid v
  have inj : Function.Injective (Ph).row := by
    intro g h e
    have hc := (hp.card_fiber ((Ph).row h)).trans p.1
    exact congrArg Subtype.val ((Nat.card_eq_one_iff_unique.mp hc).1.elim ⟨g,e⟩ ⟨h,rfl⟩)
  have o : Skin.Ordinary Ph w () :=
    ⟨rfl, le_rfl, p.1, inj, fun k => ((r.basePlace v).step_row k).symm⟩
  exact Skin.pair hp o p.2.1 p.2.2 hb

section

variable {R : Type} [Lattice R] [Ranked R] {S : Skin K.G R} {i j k : ℝ}

private lemma forward (p : Pair r v E F) (hi : 0 ≤ i) (hij : i ≤ j)
    (g : S.Good Ph j) {t} (ht : 0 ≤ t) (q : t ≤ (j-i) * (exp E.left * (Ph).L)) :
    S.rect (E.profile i) t ≤ S.rect (F.profile j) t ∧
    S.rect (F.profile i) t ≤ S.rect (E.profile j) t := by
  have hj := hi.trans hij
  obtain ⟨n, c, -⟩ := p.cluster hj
  obtain ⟨u, hu, e⟩ := Skin.portion hi hij
  rw [← e, Band.profile_mul E hj, Band.profile_mul F hj]
  apply g.cross (r.label_valid v).L_pos c le_rfl hu ht
  rw [← e] at q
  exact q.trans_eq (by ring)

/-- Reverse: either prefix j to shallow depth is covered by the bend;
the bend in turn is spanned at deep depth by complementary prefixes. -/
private lemma reverse (p : Pair r v E F) (hk : 0 ≤ k) (hi : k ≤ i) (hj : k ≤ j)
    (g : S.Good Ph (i+j-k)) {t T} (ht : 0 ≤ t)
    (shallow : t ≤ (i-k) * (exp E.left * (Ph).L))
    (deep : (i+j-k) * (exp E.right * (Ph).L) ≤ T) :
    S.rect (E.profile j) t ≤ S.rect (F.profile i) T ⊔ S.rect (E.profile (j-k)) T ∧
    S.rect (F.profile j) t ≤ S.rect (E.profile i) T ⊔ S.rect (F.profile (j-k)) T := by
  let b := i+j-k
  have jib : j ≤ b := by dsimp [b]; linarith
  have iib : i ≤ b := by dsimp [b]; linarith
  have hb := hk.trans (hj.trans jib)
  have hp := (r.label_valid v).L_pos
  obtain ⟨n, c, he, stock, strip⟩ := p.cluster hb
  let z := S.bend (E.profile b) (b * (Ph).L)
  have cover : S.rect (E.profile j) t ≤ z ∧ S.rect (F.profile j) t ≤ z := by
    obtain ⟨u, hu, e⟩ := Skin.portion (hk.trans hj) jib
    have price := mul_nonneg hb hp.le
    have depth : t ≤ (1-u) * (b * (Ph).L * exp E.left) := by
      have q : i-k = (1-u) * b := by rw [sub_mul, e]; dsimp [b]; ring
      exact shallow.trans_eq (by rw [q]; ring)
    rw [← e, Band.profile_mul E hb, Band.profile_mul F hb]
    refine ⟨g.low hp c.left le_rfl hu price ht depth, ?_⟩
    dsimp only [z]
    rw [g.cluster c le_rfl]
    apply g.low hp c.right le_rfl hu (mul_nonneg price (exp_pos _).le) ht
    rwa [Skin.shift_price]
  have depth : b * (Ph).L * exp E.right ≤ T := by
    rw [mul_assoc, mul_comm (Ph).L]
    exact deep
  have span {u} (hu : u ∈ Set.Icc (0:ℝ) 1) :
      z ≤ S.rect (E.profile (u*b)) T ⊔ S.rect (F.profile ((1-u)*b)) T := by
    rw [Band.profile_mul E hb, Band.profile_mul F hb]
    exact (g.sew hp c le_rfl he stock hu strip depth).2
  obtain ⟨u, hu, e⟩ := Skin.portion (hk.trans hi) iib
  have e' : (1-u)*b = j-k := by rw [sub_mul, e]; dsimp [b]; ring
  refine ⟨cover.1.trans ?_, cover.2.trans ?_⟩
  · rw [sup_comm]
    simpa only [sub_sub_cancel, e, e'] using span (Skin.flip_unit hu)
  · simpa only [e, e'] using span hu

end

section

variable {I : Type} {n : I → ℝ} {R : AR n} {s' : R.Stationary} {v : I} {X : R.C}
  (Q : R.Room s' v X) {x y z : Sb (R.gen X)} {l t u : ℝ}

private lemma see (x : Sb (R.gen X)) (l u : ℝ) :
    Q.lift (R.sp v x l u) = shift (Q.prism.strip 0 (u-l) x) l := by
  rw [Prism.shift_strip, zero_add, sub_add_cancel, AR.Room.prism_strip]

private lemma down (h : Q.prism.strip 0 (u-l) x ≤ Q.prism.strip 0 (u-l) y) :
    R.sp v x l u ≤ R.sp v y l u := by
  rw [← Q.lift_le, see, see]
  exact shift_mono h le_rfl

private lemma downTwo (tu : t ≤ u)
    (h : Q.prism.strip 0 (t-l) x ≤ Q.prism.strip 0 (u-l) y ⊔ Q.prism.strip 0 (u-l) z) :
    ((R.win v X).ch l t l u).push (R.sp v x l t) ≤ R.sp v y l u ⊔ R.sp v z l u := by
  rw [← Q.lift_le, Q.lift_push le_rfl tu, sup_eq_left.mpr (Q.shift_le_lift _),
    Q.lift_sup, see, see, see, ← shift_sup]
  exact shift_mono h le_rfl

end

public theorem cross {L : Panel.Law Ω} {C : Chart A} (g : A.Good L) (H : C.Law)
    (v : FinPlace P) : Cross C v where
  forward {ν} fit {E F} p {i j} hi hij a {l u} lu q := by
    obtain ⟨_, law⟩ := (hubAPI g H fit v).wedge
    have good := law (hi.trans hij) a.1 a.2
    have e := forward p hi hij good (sub_nonneg.mpr lu) q
    exact ⟨down (A.rooms _ _) e.1, down (A.rooms _ _) e.2⟩
  reverse {ν} fit {E F} p {i j k} hk hi hj a {l t u} ht tu low deep := by
    obtain ⟨_, law⟩ := (hubAPI g H fit v).wedge
    have good := law (by linarith) a.1 a.2
    have e := reverse p hk hi hj good (sub_nonneg.mpr ht) low deep
    exact ⟨downTwo (A.rooms _ _) tu e.1, downTwo (A.rooms _ _) tu e.2⟩
  arc {ν} fit {X Y n} hx hy shift {i j} hi hj le a {l u} lu q := by
    obtain ⟨_, law⟩ := (hubAPI g H fit v).wedge
    have h : 0 ≤ Y.total j := mul_nonneg hj (Nat.cast_nonneg _)
    have good := law h a.1 a.2
    exact down (A.rooms _ _) (good.coincide (r.label_valid v) le_rfl hi hj hx hy shift le le_rfl
      (sub_nonneg.mpr lu) q)

end Compare
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm
