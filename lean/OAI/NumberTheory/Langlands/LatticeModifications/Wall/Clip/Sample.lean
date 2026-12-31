module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Tests
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Witt

/-!
The universal probe on a given perfect point, tag and depth.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip

open AG Space CategoryTheory

variable {R : Roster} {S : Shape R}
  {X Y : Space R.k} {G : GD X} {H : GD Y}
  {Z : Space (WittVector R.p R.k)}
  {T : Trait S} {j : S.Panel}
  {t : Parameter G} {u : EStamp G}
  {B B' : R.Alg}

open WittVector

lemma pegTag_map (T : Trait S) (j : S.Panel) (a : B) (f : B ⟶ B') :
    WittVector.map f.hom.toRingHom (pegTag T j a) = pegTag T j (f a) := by
  rw [pegTag, pegTag, map_sub, map_natCast, map_teichmuller]
  exact congrArg (fun b => (R.p : WittVector R.p B') - teichmuller R.p b) (T.map_eval a f.hom j)

lemma pegTag_wide (T : Trait S) (j : S.Panel) (a : B) [PerfectRing B R.p] :
    Wide a (pegTag T j a) where
  perfect := inferInstance
  char := by rw [← map_natCast (algebraMap R.k B), CharP.cast_eq_zero R.k R.p, map_zero]
  div := by
    rw [pegTag, sub_sub_cancel]
    apply map_dvd
    have h : Polynomial.X ∣ T.q j := Polynomial.X_dvd_iff.mpr (by
      rw [Polynomial.coeff_zero_eq_eval_zero, T.vanishes])
    simpa [Trait.eval] using map_dvd (Polynomial.aeval a) h

def Basin.tank (z : WittVector R.p B) (r : B) : Tank R :=
  letI := ((Basin.tot z r).comp (WittVector.map (algebraMap R.k B))).toAlgebra
  CommAlgCat.of _ (Basin z r)

structure Sample (T : Trait S) (j : S.Panel) (t : Parameter G) (u : EStamp G)
    (x : X B) (z : WittVector R.p B) (r : B) : Prop where
  perfect : PerfectRing B R.p
  divides : u.ideal.val x ≤ Ideal.span {r}
  tag : pegTag T j (t.val x) = z

namespace Sample

variable {x : X B} {z : WittVector R.p B} {r : B}
  {x' : X B'} {z' : WittVector R.p B'} {r' : B'}

lemma wide (s : Sample T j t u x z r) : Wide (t.val x) z := by
  rw [← s.tag]
  have := s.perfect
  apply pegTag_wide

lemma probe (s : Sample T j t u x z r) :
    Probe T j t u x r (Basin.tot z r) (C := Basin.tank z r) where
  perfect := s.perfect
  divides := s.divides
  kill := Basin.tot_zero ..
  tag := by rw [s.tag]; exact Basin.tot_tag ..
  coeff _ := rfl

def point (s : Sample T j t u x z r) (w : Through T j t u Z) : Z (Basin.tank z r) :=
  w.point s.probe

def ideal (s : Sample T j t u x z r) (w : Through T j t u Z) (I : QIdeal Z) :
    Ideal (Basin z r) :=
  I.val (s.point w)

lemma dvd (s : Sample T j t u x z r) {n : ℕ} (c : Cap t u n) : r ∣ t.val x ^ n :=
  Ideal.mem_span_singleton.mp (s.divides (c x))

lemma map_tag (s : Sample T j t u x z r) (s' : Sample T j t u x' z' r')
    (f : B ⟶ B') (h : X.map f x = x') :
    WittVector.map f.hom.toRingHom z = z' := by
  rw [← s.tag, ← s'.tag, pegTag_map, t.map, h]

section Naturality

variable (s : Sample T j t u x z r) (s' : Sample T j t u x' z' r')
  (f : B ⟶ B') (hx : X.map f x = x') (hr : r' ∣ f r)

def send (hx : X.map f x = x') (hr : r' ∣ f r) :
    Basin.tank z r ⟶ Basin.tank z' r' :=
  ConcreteCategory.ofHom (C := CommAlgCat (WittVector R.p R.k)) {
    toRingHom := Basin.change f.hom.toRingHom (s.map_tag s' f hx) hr
    commutes' := by
      intro v
      apply congrArg (Basin.tot z' r')
      ext
      rw [map_coeff, map_coeff, map_coeff]
      exact f.hom.commutes _ }

lemma send_point (w : Through T j t u Z) :
    Z.map (s.send s' f hx hr) (s.point w) = s'.point w :=
  w.naturality f _ _ _ hx hr (fun _ => rfl)

lemma map_ideal (w : Through T j t u Z) (I : QIdeal Z) :
    Ideal.map (Basin.change f.hom.toRingHom (s.map_tag s' f hx) hr) (s.ideal w I) =
      s'.ideal w I := by
  unfold ideal
  rw [← s.send_point s' f hx hr, I.naturality]
  rfl

end Naturality

section Universal

variable (s : Sample T j t u x z r) (w : Through T j t u Z) (I : QIdeal Z)
  {C : Tank R} {ψ : WittVector R.p B →+* C} (p : Probe T j t u x r ψ)

include s p in
lemma hit : ψ z = 0 := by rw [← s.tag, p.tag]

def pour : Basin.tank z r ⟶ C :=
  ConcreteCategory.ofHom (C := CommAlgCat (WittVector R.p R.k)) {
    toRingHom := Basin.pour ψ (s.hit p) p.kill
    commutes' := p.coeff }

lemma pour_point : Z.map (s.pour p) (s.point w) = w.point p := by
  apply w.naturality (𝟙 _) _ _ _ (X.map_id _) dvd_rfl
  intro v
  change ψ v = ψ (WittVector.map (RingHom.id _) v)
  simp

lemma pour_ideal :
    Ideal.map (Basin.pour ψ (s.hit p) p.kill) (s.ideal w I) = I.val (w.point p) := by
  rw [← s.pour_point, I.naturality]
  rfl

lemma pour_span (a : B) (h : s.ideal w I = Ideal.span {Basin.hand z r a}) :
    I.val (w.point p) = Ideal.span {ψ (teichmuller R.p a)} := by
  rw [← s.pour_ideal, h, Ideal.map_span, Set.image_singleton, Basin.pour_hand]

lemma passes_iff : w.Passes I x r ↔ s.ideal w I = ⊥ := by
  refine ⟨fun h => h.2 s.probe, fun h => ⟨s.divides, ?_⟩⟩
  intro _ _ p
  rw [← s.pour_ideal, h, Ideal.map_bot]

end Universal

end Sample

lemma Cut.passes_iff [PerfectRing B R.p] [IsLocalRing B] {x : X B}
    {w : Through T j t u Z} {I : QIdeal Z} {d : EStamp G} {n : ℕ} {r : B}
    (cut : Cut w I d) (c : Cap t u n) (reg : IsLeftRegular (t.val x)) :
    w.Passes I x r ↔ d.ideal.val x ≤ Ideal.span {r} := by
  by_cases hx : u.ideal.val x ≤ Ideal.span {r}
  · let s : Sample T j t u x (pegTag T j (t.val x)) r := ⟨inferInstance, hx, rfl⟩
    obtain ⟨a,ha⟩ := d.stamp.principal x
    change d.ideal.val x = _ at ha
    have e : s.ideal w I = Ideal.span {Basin.hand _ _ a} :=
      cut.image s.probe reg ha
    rw [s.passes_iff, e, ha, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton,
      Ideal.span_singleton_eq_bot]
    exact Basin.read s.wide reg (s.dvd c) a
  · exact iff_of_false (fun h => hx h.1) (fun h => hx ((cut.le _).trans h))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip
