# Experimento Piloto — Problema de Erdős #475 (Conjetura de Graham en $\mathbb{F}_p \setminus \{0\}$)

## Enunciado
Sea $p$ un número primo. Para cualquier subconjunto $A \subseteq \mathbb{F}_p \setminus \{0\}$, ¿existe siempre un ordenamiento $a_1, \dots, a_t$ de $A$ tal que todas las sumas parciales no vacías $\sum_{k=1}^m a_k \pmod p$ ($1 \le m \le t$) sean distintas dos a dos?

## Brecha exacta en `google-deepmind/formal-conjectures` (`475.lean`)
- En el repositorio oficial de Google DeepMind (`FormalConjectures/ErdosProblems/475.lean`), la verificación exhaustiva actual (`erdos_475.variants.primes_below_eight`) se detiene en **$p < 8$** ($p \in \{2, 3, 5, 7\}$) porque prueba permutaciones por fuerza bruta ($O(t!)$).
- Teóricamente, la literatura cubre $t \le 12$, $p - 3 \le t \le p - 1$ y primos suficientemente grandes.
- Por tanto, las **primeras fronteras finitas abiertas** de forma directa son:
  - **$p = 17$:** solo queda abierta la talla $t = 13$ ($\binom{16}{13} = 560$ subconjuntos, que bajo la acción multiplicativa de $\mathbb{F}_{17}^\times$ colapsan en **solo 35 órbitas**).
  - **$p = 19$:** solo quedan abiertas las tallas $t \in \{13, 14, 15\}$ (**692 órbitas** en total).

## Archivos del experimento
- `verifier.py`: verificador independiente en Python puro (<45 líneas) fiel a `Erdos475.IsValidOrdering`.
- `orbit_solver.py`: solver con reducción por órbitas de $\mathbb{F}_p^\times$ y DFS con máscara de bits.
- `lean_cert_gen.py`: generador de certificado verificable directamente por el kernel de Lean 4 (`decide`, sin `sorry` ni `native_decide`) en `lean_verifier/LeanVerifier/Erdos475Cert.lean`.

## Cómo ejecutar
```powershell
.\.venv\Scripts\python.exe -m experiments.p475_fp_orderings.orbit_solver
.\.venv\Scripts\python.exe -m experiments.p475_fp_orderings.lean_cert_gen
.\.venv\Scripts\python.exe -m src.audit_proof --project-dir lean_verifier --module LeanVerifier.Erdos475Cert --theorem LeanVerifier.Erdos475Cert.p17_t13_all_orbits_valid
```

## Siguiente paso para PR a `google-deepmind/formal-conjectures` y Palomar
Formalizar en `475.lean` el lema de invariancia por dilatación (`c • A` con $c \in \mathbb{F}_p^\times$) + la tabla de testigos explícitos para $p = 11, 13, 17, 19$, pasando de `primes_below_eight` a `primes_below_twenty` con comprobación en $O(t)$ en el kernel.
