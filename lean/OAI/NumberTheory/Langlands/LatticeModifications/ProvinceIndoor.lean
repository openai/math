module

public import OAI.NumberTheory.Langlands.LatticeModifications.Legend.Patch.Regular
public import OAI.NumberTheory.Langlands.LatticeModifications.Palettes

/-!
# Indoor manometer

All geometric controls of the Burner, from one manometer uniform
across the terrains in a region. Normalize a possibly tiny balanced
payer to a macroscopic palette in the positive-slot box; then the
couplet cost bound grows like the inverse scaling but its power
is offset exactly by the tiny volume. For ordinary shapes the
couplet is available at zero fee; no uniform Era window width is
needed for that input.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply Vacuum Boiler

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {t : Terrain l y} {f : Face} {D : Set (Terrain l y)}

private lemma vivid_one (t : Terrain l y) (s) (x : Col → ℝ)
    (h : f.focus s (fun i : f => x i) = (fun i : f => x i)) :
    t.vivid f {s} (fun i : f => x i) = t.volume f s x := by
  rw [Terrain.vivid, FieldSetup.vibrance, Fintype.prod_unique]
  change S.clock.lenRR 0 (S.clock.bleed (t.sched.paint f (f.focus s (fun i : f => x i)))) = _
  rw [h, Schedule.paint,ClockData.bleed_tint]
  rfl

private lemma by_face {A : Badges} (e : A.face ⊆ f) : A.slots ⊆ f.slots := by
  rintro s hs
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
  exact Finset.mem_image_of_mem _ (e (Finset.mem_image_of_mem _ ha))

private lemma dye_volume {A : Badges} (t : Terrain l y) {s} (e : A.slots = {s}) :
    t.vivid f {s} (A.dyes f) = t.volume f s (Vacuum.width A) := by
  refine vivid_one t s (Vacuum.width A) ?_
  change f.focus s (A.dyes f) = A.dyes f
  rw [← Badges.dyes_slot]
  congr 1
  ext b
  rw [Badges.mem_atSlot]
  exact and_iff_left_of_imp fun h => Finset.mem_singleton.mp (e ▸ Finset.mem_image_of_mem _ h)

namespace Legend.Patch
variable (b : Terrain.TintBounds f D)
  {m : ℝ → ℝ → ℝ → ℝ} (hp : ∀ δ R ε, 1 ≤ m δ R ε)

private noncomputable def dial (hp : ∀ δ R ε, 1 ≤ m δ R ε) : Manometer where
  slots := f.slots.card
  ceiling := b.top
  gem := b.low 1 1
  upper R δ η := b.top (max R 1) *
    (m (min δ (1/2)) (max R 1) η) ^ (S.clock.totalDim * f.slots.card)
  lower R δ _ := b.low (min δ (1/2)) (max R 1)
  ceiling_pos := b.top_pos
  gem_pos := b.low_pos ..
  upper_pos _ _ _ := mul_pos (b.top_pos _) (pow_pos (zero_lt_one.trans_le (hp ..)) _)
  lower_pos _ _ _ := b.low_pos ..

variable (mem : t ∈ D) (legal : Terrain.Legal f t)
  {B : Shelf} (inc : B.inventory.face ⊆ f)
  {σ : Type}

include mem legal inc

private lemma gem {s} (z : ({s} : Finset ℕ) ⊆ f.slots)
    {L : Legend l y {s} σ} (h : L.Honest)
    {g : Face} (e : g ⊆ B.inventory.face) (gs : g.slots = {s}) :
    Ray L.O (L.width t) (dial b hp) S.clock.totalDim B (t.volume f) s g := by
  let x : f → ℝ := fun i => ray g 1 i
  have nn : 0 ≤ x := fun i => by simp [x,ray]; split <;> simp
  have focus : f.focus s x = x := by
    ext i
    rw [Face.focus_apply]
    by_cases hi : i.val ∈ g
    · have hj : i.val.1 ∈ g.slots := Finset.mem_image_of_mem _ hi
      rw [gs,Finset.mem_singleton] at hj
      exact ite_eq_left hj
    · simp [x,ray,hi]
  have box : x ∈ f.paletteBox {s} 1 1 := by
    refine Face.box nn (fun i => by simp [x,ray]; split <;> simp) ?_
    intro _ j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (gs.symm ▸ hj)
    exact ⟨⟨i,inc (e hi)⟩, rfl, by simp [x,ray,hi]⟩
  have sat := Face.saturated one_pos box
  have rayScale (a : ℝ) : ray g a = a • ray g 1 := by ext i; simp [ray]
  refine ⟨L.paint t f x,h.free.live (h.paint legal sat),?_,?_,?_⟩
  · rw [h.vivid]
    exact ⟨b.below mem z one_pos box,b.above mem z (Face.box_expand box zero_le_one le_rfl)⟩
  · intro a _
    rw [Kiln.curve,rayScale a,h.vivid,vivid_one t s (ray g 1) focus, mul_comm]
    exact ClockData.canvas_smul ..
  · intro A u
    have ea := (Finset.image_mono _ u.sub).trans inc
    rw [← L.paint_width t ea]
    constructor
    · intro a _ w
      rw [← map_smul]
      exact congrArg _ (funext fun i => congrFun (w.trans (rayScale a)) i.val)
    · intro R hr w
      have r : A.dyes f ≤ R • x := by
        rw [rayScale R] at w
        exact fun i => w i
      simpa only [smul_zero,sub_zero] using
        (h.exact_couplet legal _ _ sat r (lt_add_one R) (by positivity)).pays

private lemma carries {Z} (z : Z ⊆ f.slots)
    {L : Legend l y Z σ} (h : L.Honest)
    (c : L.CarriesAll f D m) (active : Z = B.active.slots)
    (deep : Prop) (wx : (∀ j ∈ f.slots, (y j).Ordinary) ∨ deep) :
    Boiler.Carries L.O (L.width t) (dial b hp) B deep := by
  intro R δ η hR hd he X Y sx sy _ up ample
  have fx : X.face ⊆ f := (Finset.image_mono _ sx.sub).trans inc
  have fy : Y.face ⊆ f := (Finset.image_mono _ sy.sub).trans inc
  rw [← L.paint_width t fx, ← L.paint_width t fy]
  have small (A : Badges) (i : A ⊆ X ∪ Y) : UpTo R A :=
    fun c => le_trans
      (Badges.dyes_mono i {c} ⟨_,Finset.mem_singleton_self c⟩) (up c)
  have xbox : X.dyes f ∈ f.paletteBox Z 0 (max R 1) :=
    Face.box_expand (Face.box_ctx (small _ Finset.subset_union_left)) le_rfl (le_max_left ..)
  obtain ⟨s,x,pos,le,one,eq,box⟩ :=
    Face.box_payer (small _ Finset.subset_union_right) fy (sy.slots.trans active.symm)
      (Fat δ Y) id ample
  have fat : 0 < min δ (1/2) := by positivity
  obtain ⟨g,low,zero,play⟩ :=
    c.box (fun _ _ _ => zero_lt_one.trans_le (hp ..)) h legal mem fat he xbox box
  let n := m (min δ (1/2)) (max R 1) η
  have hn : 1 ≤ n := hp ..
  rw [← eq,map_smul]
  refine ⟨s • g,n/s,(le_div_iff₀ pos).mpr ((one_mul s).le.trans (le.trans hn)),
    play.payer.smul h.sound pos,?_,?_,?_,?_,?_⟩
  · rw [smul_smul,smul_smul,div_mul_cancel₀ _ pos.ne']
    simpa only [sub_zero] using play.pays
  · intro i
    exact (mul_le_mul_of_nonneg_left (low i) pos.le).trans (mul_le_of_le_one_left he.le le)
  · rcases wx with o | w
    · right
      rw [zero (fun j hj => o j (z hj)),smul_zero]
    exact Or.inl w
  · have scale : L.O.gross (s • L.paint t f x) =
        L.O.gross (L.paint t f x) * s ^ L.O.dim :=
      h.gross_scale (t.wash Z f (s • x)) ((L.paint t f).map_smul s x).symm pos.ne'
    rw [scale,mul_assoc,← mul_pow,mul_div_cancel₀ n pos.ne',h.vivid,h.dim]
    exact mul_le_mul (b.above mem z (Face.box_expand box fat.le le_rfl))
      (pow_le_pow_right₀ hn (Nat.mul_le_mul_left _ (Finset.card_le_card z)))
      (pow_nonneg (zero_le_one.trans hn) _) (b.top_pos _).le
  · intro p
    rw [one p, one_smul, h.vivid]
    exact b.below mem z fat box

omit mem legal inc

public theorem Covers.regular {P : Patch l}
    (h : P.Covers f D) (d : Terrain.Weft f D) :
    ∃ M, P.Regular f D M := by
  obtain ⟨b⟩ := d.tint_bounds
  obtain ⟨m,hp,tour⟩ := h.tour d
  refine ⟨dial b hp,?_⟩
  intro t mem legal B inc Z s ne
  have z := s.trans (by_face inc)
  obtain ⟨σ,L,op,c⟩ := tour t mem Z z ne
  have l := op.honest
  have width (A) (e : A ⊆ B.inventory) : L.width t A = L.paint t f (A.dyes f) :=
    (L.paint_width t ((Finset.image_mono _ e).trans inc)).symm
  refine ⟨σ,L,op,?_⟩
  intro mix deep wx
  refine {
    mixable := mix
    free := l.free
    dim := l.dim
    card := Finset.card_le_card z
    linear := ?_
    bound := ?_
    unary := ?_
    ray := ?_
    carries := fun a => carries b hp mem legal inc z l c a _ wx
  }
  · intro A B n a b w
    rw [width A a.sub,width B b.sub, ← map_nsmul]
    refine congrArg _ (funext fun i => ?_)
    have e := congrFun w i
    change (B.width i : ℚ) = n • (A.width i : ℚ) at e
    change (B.width i : ℝ) = n • (A.width i : ℝ)
    simp [e]
  · intro R _ A a up
    rw [width A a.sub,l.vivid]
    exact b.above mem z (Face.box_ctx up)
  · intro j e A a
    subst Z
    rw [width A a.sub,l.vivid]
    exact dye_volume t a.slots
  · intro j e _ g inc' slots
    subst Z
    exact gem b hp mem legal inc z l inc' slots

end Legend.Patch
end OAI.NumberTheory.Langlands.LatticeModifications
