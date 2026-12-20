module
public import OAI.NumberTheory.RankCircuits.Crystal.Center

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC

namespace Sheet
variable {s : Sheet}

abbrev GG (s : Sheet) := s.G × s.G

def Fiber (s : Sheet) (d k : ℤ) (z : Z) (f : s.GG → ℂ) : Prop :=
  ∀ t, ∃ F, s.T.Sec d (z + k • t.val.up) F ∧
    ∀ x, F x.val.up = f (x,t) * phase (k • t.val.up) x.val.up

/-- Bivariate sampled sections, off-diagonal degree k. -/
structure Quad (s : Sheet) (d e k : ℤ) (z w : Z) (f : s.GG → ℂ) : Prop where
  fst : s.Fiber d k z f
  snd : s.Fiber e k w (f ∘ Prod.swap)

variable {d e d' e' k k' : ℤ} {z w z' w' : Z} {f g : s.GG → ℂ}

theorem Fiber.mul (h : s.Fiber d k z f) (h' : s.Fiber d' k' z' g) :
    s.Fiber (d+d') (k+k') (z+z') (f*g) := by
  intro t
  obtain ⟨F,hF,v⟩ := h t
  obtain ⟨G,hG,u⟩ := h' t
  exact ⟨_, (hF.mul hG).adjust rfl (by rw [add_smul]; abel), fun x => by
    rw [v,u,add_smul,phase.add_left,Pi.mul_apply]
    exact mul_mul_mul_comm ..⟩

theorem Quad.mul (h : s.Quad d e k z w f) (h' : s.Quad d' e' k' z' w' g) :
    s.Quad (d+d') (e+e') (k+k') (z+z') (w+w') (f*g) :=
  ⟨h.fst.mul h'.fst,h.snd.mul h'.snd⟩

theorem Quad.adjust (h : s.Quad d e k z w f) (hd : d = d') (he : e = e')
    (hk : k = k') (hz : z = z') (hw : w = w') : s.Quad d' e' k' z' w' f := by
  subst_vars; exact h

theorem Quad.swap (h : s.Quad d e k z w f) : s.Quad e d k w z (f ∘ Prod.swap) :=
  ⟨h.snd,h.fst⟩
theorem Quad.congr (h : s.Quad d e k z w f) (e' : ∀ t, f t = g t) :
    s.Quad d e k z w g := funext e' ▸ h

/-- Combination argument on the cover. -/
def lin (s : Sheet) (a b : ℤ) (t : s.GG) : Z :=
  a • t.1.val.up + b • t.2.val.up

/-- Combination argument on the grid. -/
def combine (s : Sheet) (a b : ℤ) (t : s.GG) : s.G :=
  a • t.1 + b • t.2

theorem pr_lin (a b) (t : s.GG) : pr (s.lin a b t) = (s.combine a b t).val := by
  simp [lin,combine]

/-- A section evaluated on a line has the rank-one class. -/
theorem sec_line {F} (h : s.T.Sec d z F) (a b : ℤ) (t : s.G) :
    s.T.Sec (a^2*d) (a • z + (a*b*d) • t.val.up)
      (fun x => F (a • x + b • t.val.up) * phase ((a*b*d) • t.val.up) x) := by
  have H := (h.translate (b • t.val.up)).pull a
  rw [show a*b*d = a*(d*b) by ring,mul_smul,mul_smul]
  refine (H.adjust rfl (smul_add ..)).congr fun x => ?_
  rw [phase.zsmul_right, phase.zsmul_left a]

theorem quad_line {F} (h : s.T.Sec d z F) (a b : ℤ) :
    s.Quad (a^2*d) (b^2*d) (a*b*d) (a • z) (b • z) (F ∘ s.lin a b) := by
  constructor
  · exact fun t => ⟨_,sec_line h a b t,fun _ => rfl⟩
  · rw [mul_comm a b]
    exact fun t => ⟨_,sec_line h b a t,fun _ => by rw [add_comm]; rfl⟩

theorem quad_left {F} (h : s.T.Sec d z F) :
    s.Quad d 0 0 z 0 (fun t => F t.1.val.up) := by
  simpa [Function.comp_def,lin] using quad_line h 1 0

theorem quad_right {F} (h : s.T.Sec d z F) :
    s.Quad 0 d 0 0 z (fun t => F t.2.val.up) :=
  (quad_left h).swap

theorem quad_const (c : ℂ) : s.Quad 0 0 0 0 0 (fun _ => c) :=
  quad_left (s.T.sec_const c)

theorem Fiber.sample (h : s.Fiber d 0 z f) (bd : ∀ t, s.p.B 0 (f t)) (t : s.G) :
    s.Sample d z (fun x => f (x,t)) :=
  ⟨fun x => bd _,by simpa using h t⟩

variable {i j : ℕ} [Clean s] [Full s] [Finite s.G]
open Series

theorem quad_pad (a b : s.Pole)
    (hd : d+2 ≤ i) (he : e+2 ≤ j) (z w : Z) :
    ∃ k, (∀ t, s.p.Tight 0 (k t)) ∧
    ∀ {f}, s.Quad d e 0 z w f → (∀ t, s.p.B 0 (f t)) →
      ((center a).tensor (center b)).At (i,j) (k*f) := by
  obtain ⟨u,bu,hu⟩ := sample_center (d:=d) (Multiset.replicate i a) (by simpa) z
  obtain ⟨v,bv,hv⟩ := sample_center (d:=e) (Multiset.replicate j b) (by simpa) w
  let k := fun t : s.GG => u t.1 * v t.2
  refine ⟨k,fun _ => (bu _).mul₀ (bv _),
    fun {f} hf bd => tensor_of_row_column ?_ ?_ ?_⟩
  · intro g c h hg; exact ⟨(Mild.mer h).smul _,hg⟩
  · intro x
    have H := (hv (hf.snd.sample (fun t => bd _) x)).smul (bu x).down
    rw [show (fun y => (k*f) (x,y)) =
      u x • (v*(fun y => f (x,y))) from funext fun y => mul_assoc (u x) (v y) _]
    exact H
  · intro y
    rw [show (fun x => (k*f) (x,y)) =
      v y • (u*(fun x => f (x,y))) from funext fun x =>
        (mul_assoc (u x) (v y) _).trans (mul_left_comm _ _ _)]
    exact (hu (hf.fst.sample bd y)).smul (bv y).down

variable {a b : s.Pole}

theorem quad_diag
    (hg : s.Quad d e 0 z w g) (unit : ∀ t, s.p.Tight 0 (g t))
    (hf : s.Quad d e 0 z w (g*f)) (bd : ∀ t, s.p.B 0 ((g*f) t))
    (hd : d+2 ≤ i) (he : e+2 ≤ j) :
    ((center a).tensor (center b)).Fr (i,j) f := by
  obtain ⟨k,u,h⟩ := quad_pad a b hd he z w
  exact ⟨k*g,fun t => (u t).mul₀ (unit t), h hg (fun t => (unit t).down),
    by rw [mul_assoc]; exact h hf bd⟩

omit [Full s] [Finite s.G] in
theorem psi_clean (a : s.Pole) {x} (h : pr x ∈ grid s.M) :
    s.p.Tight 0 (s.T.psi a.u x) :=
  Clean.psi _ _ (s.inc h) (by simpa using a.mem) (by rw [a.pr_u];exact a.avoids ⟨_,h⟩)

theorem quad_ratio
    (hg : s.Quad d e k z w g) (unit : ∀ t, s.p.Tight 0 (g t))
    (hf : s.Quad d e k z w (g*f)) (bd : ∀ t, s.p.B 0 ((g*f) t))
    (r m : ℤ) (l : ℕ) (bal : r*m*l+k=0)
    (hd : r^2*l+d+2 ≤ i) (he : m^2*l+e+2 ≤ j) :
    ((center a).tensor (center b)).Fr (i,j) f := by
  let F := fun x => s.T.psi a.u x ^ l
  have sec : s.T.Sec l (l • a.u) F :=
    ((s.T.sec_psi a.u).pow l).adjust (mul_one _) rfl
  have u (t) : s.p.Tight 0 ((F ∘ s.lin r m) t) :=
    (psi_clean a (by rw [pr_lin];exact (s.combine ..).property)).pow₀ _
  have q := quad_line sec r m
  exact quad_diag ((q.mul hg).adjust rfl rfl bal rfl rfl)
    (fun t => (u t).mul₀ (unit t))
    (by rw [mul_assoc]; exact (q.mul hf).adjust rfl rfl bal rfl rfl)
    (by rw [mul_assoc]; exact fun t => (u t).down.lmul (bd t))
    hd he

/-- A bounded array given by a unary section ratio of the
indicated degree with denominator unit everywhere on the grid. -/
structure Tile (s : Sheet) (d : ℤ) (t : s.G → ℂ) : Prop where
  bd : ∀ x, s.p.B 0 (t x)
  witness : ∃ z G F, s.T.Sec d z G ∧ s.T.Sec d z F ∧
    ∀ (x : s.G) y, pr y = x.val → s.p.Tight 0 (G y) ∧ F y = G y * t x

variable {t : s.G → ℂ}

omit [Finite s.G] in
theorem Tile.fr (ht : s.Tile d t) (hd : d+2 ≤ i) : (center a).Fr i t := by
  obtain ⟨_,G,F,hg,hf,h⟩ := ht.witness
  have u x := (h x _ (pr_up _)).1
  exact sample_ratio ⟨fun x => (u x).down,_,hg,fun _ => rfl⟩ u
    ⟨fun x => (u x).down.lmul (ht.bd x),_,hf,fun x => (h x _ (pr_up _)).2⟩ hd

theorem Tile.combine {l : ℕ} (ht : s.Tile l t) (r m : ℤ) {a' b' : ℤ} (bal : r*m+a'*b'=0)
    (hi : (r^2+a'^2)*l + 2 ≤ i) (hj : (m^2+b'^2)*l + 2 ≤ j) :
    ((center a).tensor (center b)).Fr (i,j) (t ∘ s.combine a' b') := by
  obtain ⟨_,G,F,hg,hf,h⟩ := ht.witness
  have u x := (h _ _ (pr_lin a' b' x)).1
  exact quad_ratio (quad_line hg a' b') u
    ((quad_line hf _ _).congr (fun x => (h _ _ (pr_lin a' b' x)).2))
    (fun x => (u x).down.lmul (ht.bd _))
    r m l (by rw [←add_mul,bal,zero_mul]) (by rwa [←add_mul]) (by rwa [←add_mul])

omit [Finite s.G] [Full s] in
theorem Mild.tile {A : s.Basket} (ht : Mild A t) : s.Tile (Multiset.card A) t := by
  have tight (B : s.Basket) (y) (hy : pr y ∈ grid s.M) : s.p.Tight 0 (den B y) := by
    induction B using Multiset.induction_on with
    | empty => rw [den_zero]; exact s.p.t1
    | @cons a B ih => rw [den_cons]; exact (psi_clean a hy).mul₀ ih
  obtain ⟨F,h⟩ := ht.mer
  refine ⟨ht.bd,_,_,_,sec_den A,h.sec,fun x y hy =>
    ⟨tight A y (hy ▸ x.property),?_⟩⟩
  have z := hy.trans (pr_up x.val).symm
  rw [h.sec.per.congr z, h.eq, (sec_den A).per.congr z]
  ac_rfl

end Sheet
end OAI.NumberTheory.RankCircuits.Crystal
