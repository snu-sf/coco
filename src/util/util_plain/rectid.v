Require Import sflib.
(* Axioms *)
From Coq Require Import FunctionalExtensionality Eqdep.

Lemma expn_rect_id {E} {A A'}
  (EQ : A = A') (EQ' : (E -> A) = (E -> A')) :
  (fun f fx a => f (fx a)) (@eq_rect _ _ (fun H => A -> H) (@id A) _ EQ) =
    @eq_rect _ _ (fun H => (E -> A) -> H) (@id (E -> A)) _ EQ'.
Proof.
  subst. assert (EQ' = eq_refl) by apply UIP. rewrite H. ss.
Qed.
Lemma prod_rect_id {A1 A1' A2 A2'}
  (EQ1 : A1 = A1') (EQ2 : A2 = A2') (EQ' : (A1 * A2 = A1' * A2')%type) :
  (fun f1 f2 x => (f1 (fst x), f2 (snd x))) (@eq_rect _ _ (fun H => A1 -> H) (@id A1) _ EQ1) (@eq_rect _ _ (fun H => A2 -> H) (@id A2) _ EQ2) =
    @eq_rect _ _ (fun H => (A1 * A2) -> H) (@id (A1 * A2)%type) _ EQ'.
Proof.
  subst. assert (EQ' = eq_refl) by apply UIP. rewrite H. ss.
  extensionality x. destruct x. ss.
Qed.
Lemma coprod_rect_id {A1 A1' A2 A2'}
  (EQ1 : A1 = A1') (EQ2 : A2 = A2') (EQ' : (A1 + A2 = A1' + A2')%type) :
  (fun f1 f2 x => match x with
    | inl x' => inl (f1 x')
    | inr x' => inr (f2 x')
  end) (@eq_rect _ _ (fun H => A1 -> H) (@id A1) _ EQ1) (@eq_rect _ _ (fun H => A2 -> H) (@id A2) _ EQ2) =
    @eq_rect _ _ (fun H => (A1 + A2) -> H) (@id (A1 + A2)%type) _ EQ'.
Proof.
  subst. assert (EQ' = eq_refl) by apply UIP. rewrite H. ss.
  extensionality x. destruct x; ss.
Qed.